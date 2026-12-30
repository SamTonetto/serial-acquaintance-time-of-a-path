// SPDX-FileCopyrightText: 2026 Sam Tonetto
// SPDX-License-Identifier: MIT

// Section 4 of "The serial acquaintance time of a path".
//
//   c++ -std=c++17 -O2 graphs.cpp -o graphs
//   ./graphs 6 --all
//
// Vertices and agents are numbered from 0. An arrangement lists the agent
// at each vertex. Arrangements appear in lexicographic order, so index 0
// is the starting arrangement (0, 1, ..., n-1).

#include <algorithm>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Arrangement = std::vector<int>;
using Graph = std::vector<std::pair<int, int>>;  // undirected edges
using Mask = unsigned;
using Neighbors = std::vector<std::vector<int>>;

std::vector<Arrangement> all_arrangements(int n) {
    Arrangement order(n);
    std::iota(order.begin(), order.end(), 0);
    std::vector<Arrangement> orders;
    do {
        orders.push_back(order);
    } while (std::next_permutation(order.begin(), order.end()));
    return orders;
}

// One bit for each unordered pair: 01, 02, ..., 12, 13, ...
// With at most six vertices there are at most fifteen pairs.
struct Pairs {
    Graph edges;
    std::vector<std::vector<Mask>> bit;

    explicit Pairs(int n) : bit(n, std::vector<Mask>(n)) {
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                bit[u][v] = bit[v][u] = 1u << edges.size();
                edges.emplace_back(u, v);
            }
        }
    }

    Mask all() const {
        return (1u << edges.size()) - 1;
    }

    Graph decode(Mask mask) const {
        Graph graph;
        for (auto [u, v] : edges) {
            if (mask & bit[u][v]) {
                graph.emplace_back(u, v);
            }
        }
        return graph;
    }

    // Relabelling vertices gives an isomorphic graph. When labels are
    // agents, the very same operation gives the pairs currently meeting.
    Mask relabel(const Graph& graph, const Arrangement& labels) const {
        Mask result = 0;
        for (auto [u, v] : graph) {
            result |= bit[labels[u]][labels[v]];
        }
        return result;
    }
};

// Visit graphs in increasing mask order. On seeing a new graph, mark
// all its labellings so we retain exactly one copy up to isomorphism.
std::vector<Graph> representatives(const Pairs& pairs, const std::vector<Arrangement>& orders) {
    std::vector<bool> seen(pairs.all() + 1);
    std::vector<Graph> graphs;
    for (Mask mask = 0; mask <= pairs.all(); ++mask) {
        if (seen[mask]) {
            continue;
        }
        Graph graph = pairs.decode(mask);
        for (const auto& labels : orders) {
            seen[pairs.relabel(graph, labels)] = true;
        }
        graphs.push_back(graph);
    }
    return graphs;
}

// Both searches use the same moves. Each neighbor differs by a single
// swap along an edge of the original graph.
Neighbors swap_neighbors(const Graph& graph, const std::vector<Arrangement>& orders) {
    std::map<Arrangement, int> index;
    for (std::size_t i = 0; i < orders.size(); ++i) {
        index[orders[i]] = static_cast<int>(i);
    }

    Neighbors neighbors(orders.size());
    for (std::size_t i = 0; i < orders.size(); ++i) {
        for (auto [u, v] : graph) {
            Arrangement next = orders[i];
            std::swap(next[u], next[v]);
            neighbors[i].push_back(index.at(next));
        }
    }
    return neighbors;
}

// First search: d_G from the fixed start to each arrangement.
// Renaming agents can take any starting arrangement to this one, so
// the largest of these distances is D(G) for a connected graph.
std::vector<int> swap_distances(const Neighbors& neighbors) {
    std::vector<int> distance(neighbors.size(), -1);
    std::queue<int> pending;
    distance[0] = 0;
    pending.push(0);
    while (!pending.empty()) {
        int current = pending.front();
        pending.pop();
        for (int next : neighbors[current]) {
            if (distance[next] == -1) {
                distance[next] = distance[current] + 1;
                pending.push(next);
            }
        }
    }
    return distance;
}

struct State {
    int arrangement;
    Mask met;
};

struct Optimum {
    int swaps;
    std::vector<int> endings;
};

// Second search: histories reaching the same arrangement with the same
// set of past meetings have exactly the same possible continuations.
Optimum shortest_complete_schedules(const Neighbors& neighbors,
                                    const std::vector<Mask>& adjacent, Mask all_pairs) {
    std::vector<std::vector<bool>> seen(neighbors.size(), std::vector<bool>(all_pairs + 1));
    std::vector<State> layer = {{0, adjacent[0]}};  // Count meetings before the first swap.
    seen[0][adjacent[0]] = true;

    for (int swaps = 0; !layer.empty(); ++swaps) {
        // Collect every distinct ending at the first successful depth.
        std::vector<int> endings;
        for (auto [order, met] : layer) {
            if (met == all_pairs) {
                endings.push_back(order);
            }
        }
        if (!endings.empty()) {
            return {swaps, endings};
        }

        std::vector<State> next_layer;
        for (auto [order, met] : layer) {
            for (int next : neighbors[order]) {
                Mask updated = met | adjacent[next];
                if (!seen[next][updated]) {
                    seen[next][updated] = true;
                    next_layer.push_back({next, updated});
                }
            }
        }
        layer.swap(next_layer);
    }
    throw std::logic_error("No complete schedule on a connected graph");
}

// Theorem 5: pi sends each agent to the agent who should be in its place.
// Count every cycle, including fixed points.
int complete_graph_distance(const Arrangement& ending, const Arrangement& target) {
    int n = static_cast<int>(ending.size());
    Arrangement pi(n);
    for (int v = 0; v < n; ++v) {
        pi[ending[v]] = target[v];
    }

    int cycles = 0;
    std::vector<bool> seen(n);
    for (int agent = 0; agent < n; ++agent) {
        if (!seen[agent]) {
            ++cycles;
            for (int x = agent; !seen[x]; x = pi[x]) {
                seen[x] = true;
            }
        }
    }
    return n - cycles;
}

void report_graph(int n, const Graph& graph, int sac, int diameter, int bound) {
    std::cout << "n" << n << " edges";
    for (auto [u, v] : graph) {
        std::cout << " " << u << v;
    }
    std::cout << " | SAC " << sac << " D " << diameter << " bound " << bound
              << (sac == bound ? " TIGHT" : "") << '\n';
}

int main(int argc, char* argv[]) {
    const bool list_all = argc == 3 && std::string(argv[2]) == "--all";
    if ((argc != 2 && !list_all) || std::string(argv[1]).size() != 1 ||
        argv[1][0] < '2' || argv[1][0] > '6') {
        std::cerr << "Usage: graphs <2-6> [--all]\n";
        return 2;
    }

    const int n = argv[1][0] - '0';
    const Pairs pairs(n);
    const auto orders = all_arrangements(n);
    int connected = 0;
    int tight = 0;
    int violations = 0;
    long long tests = 0;

    for (const Graph& graph : representatives(pairs, orders)) {
        const auto neighbors = swap_neighbors(graph, orders);
        const auto distance = swap_distances(neighbors);

        // Swaps cannot move an agent between components. Conversely, on a
        // connected graph, swaps along paths can realize any permutation.
        if (std::find(distance.begin(), distance.end(), -1) != distance.end()) {
            continue;
        }
        ++connected;
        const int diameter = *std::max_element(distance.begin(), distance.end());
        const int bound = diameter - (n - 1);

        std::vector<Mask> adjacent;
        for (const auto& order : orders) {
            adjacent.push_back(pairs.relabel(graph, order));
        }
        const auto [sac, endings] = shortest_complete_schedules(neighbors, adjacent, pairs.all());
        if (sac < bound) {
            ++violations;
        }
        if (sac == bound) {
            ++tight;
        }

        // Additional check for every shortest ending and every target:
        // d_G(start, target) <= SAC(G) + d_K(ending, target).
        for (int ending : endings) {
            for (std::size_t target = 0; target < orders.size(); ++target) {
                ++tests;
                int extra = complete_graph_distance(orders[ending], orders[target]);
                if (distance[target] > sac + extra) {
                    ++violations;
                }
            }
        }

        // At order six the short listing shows just the equality cases.
        if (list_all || n < 6 || sac == bound) {
            report_graph(n, graph, sac, diameter, bound);
        }
    }

    std::cout << "n=" << n << " graphs " << connected << " violations " << violations
              << " tight " << tight << " pointwise tests " << tests << '\n';
    return violations == 0 ? 0 : 1;
}
