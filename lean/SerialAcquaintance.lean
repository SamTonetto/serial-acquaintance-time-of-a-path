-- SPDX-FileCopyrightText: 2026 Sam Tonetto
-- SPDX-License-Identifier: MIT

import Mathlib

/-!
# The serial acquaintance time of a path

One agent stands on each vertex of a graph `G`, and a swap exchanges the two agents at the ends of
an edge. The serial acquaintance time `SAC G` is the least number of swaps after which every two
agents have been adjacent at some moment.

To see what is being claimed, read only the section "Definitions" and the last section, "The
theorems". Lean checks everything in between.

As in the paper, mark one meeting of each unordered pair and process the marks backwards.
At each mark, exchange the two agents if they are still in the same cycle of the permutation
comparing the current final arrangement with the target.
-/

namespace SerialAcquaintance

open Equiv Equiv.Perm

variable {V : Type*} [DecidableEq V]

/-! ## Definitions -/

/-- `line t i` is the agent on vertex `i` after `t` swaps. Each of the `M` swaps exchanges the agents
at the two ends of an edge of `G`. -/
def IsSchedule (G : SimpleGraph V) (M : ℕ) (line : ℕ → Perm V) : Prop :=
  ∀ t < M, ∃ i j, G.Adj i j ∧ line (t + 1) = line t * swap i j

/-- `a` and `b` are adjacent at some moment, the start and the end included. -/
def Meet (G : SimpleGraph V) (M : ℕ) (line : ℕ → Perm V) (a b : V) : Prop :=
  ∃ t ≤ M, ∃ i j, G.Adj i j ∧ line t i = a ∧ line t j = b

/-- A complete schedule: every agent starts on its own vertex, and every two agents meet. -/
def IsComplete (G : SimpleGraph V) (M : ℕ) (line : ℕ → Perm V) : Prop :=
  line 0 = 1 ∧ IsSchedule G M line ∧ ∀ a b, a ≠ b → Meet G M line a b

/-- The serial acquaintance time: the least number of swaps in a complete schedule. -/
noncomputable def SAC (G : SimpleGraph V) : ℕ := sInf {M | ∃ line, IsComplete G M line}

/-- `k` swaps can turn the arrangement `p` into `q`. -/
def Reach (G : SimpleGraph V) (k : ℕ) (p q : Perm V) : Prop :=
  ∃ line, IsSchedule G k line ∧ line 0 = p ∧ line k = q

/-- The swap distance: the least number of swaps that turn `p` into `q`. -/
noncomputable def swapDist (G : SimpleGraph V) (p q : Perm V) : ℕ := sInf {k | Reach G k p q}

/-- The swap diameter `D(G)`: the largest distance between two arrangements. -/
noncomputable def swapDiam [Fintype V] (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup fun x : Perm V × Perm V => swapDist G x.1 x.2

/-- The arrangement after swapping along the edges in the list `w`, in order, if agent `v` starts
on vertex `v`. -/
def follow (w : List (V × V)) : Perm V := (w.map fun e => swap e.1 e.2).prod

/-- The number of cycles of `R`, including fixed points. -/
noncomputable def loops {α : Type*} [Fintype α] (R : Perm α) : ℕ :=
  Nat.card (Quotient (SameCycle.setoid R))

/-! ## Cutting loops -/

/-- Cutting: if `a` and `b` share a loop of `R`, they do not share one of `swap a b * R`. -/
theorem cut_separates {α : Type*} [Fintype α] [DecidableEq α] {R : Perm α} {a b : α}
    (hab : a ≠ b) (h : R.SameCycle a b) : ¬ (swap a b * R).SameCycle a b := by
  classical
  have hex : ∃ j : ℕ, (R ^ j) a = b := by
    obtain ⟨j, -, hj⟩ := h.exists_pow_eq'
    exact ⟨j, hj⟩
  set j := Nat.find hex with hj
  have hjb : (R ^ j) a = b := Nat.find_spec hex
  have hmin : ∀ i < j, (R ^ i) a ≠ b := fun i hi => Nat.find_min hex hi
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0] at hjb; exact absurd (by simpa using hjb) hab
    · exact h0
  -- the first part of the loop is closed under the new permutation
  have key : ∀ k : ℕ, ∃ i < j, ((swap a b * R) ^ k) a = (R ^ i) a := by
    intro k
    induction k with
    | zero => exact ⟨0, hj0, by simp⟩
    | succ k ih =>
      obtain ⟨i, hi, hk⟩ := ih
      rw [pow_succ', Perm.mul_apply, hk, Perm.mul_apply, ← Perm.mul_apply R, ← pow_succ']
      rcases Nat.lt_or_ge (i + 1) j with h1 | h1
      · refine ⟨i + 1, h1, swap_apply_of_ne_of_ne ?_ (hmin _ h1)⟩
        intro ha
        apply hmin (j - (i + 1)) (by omega)
        have : (R ^ (j - (i + 1) + (i + 1))) a = b := by rwa [Nat.sub_add_cancel h1.le]
        rwa [pow_add, Perm.mul_apply, ha] at this
      · have : i + 1 = j := by omega
        exact ⟨0, hj0, by rw [this, hjb]; simp⟩
  intro hs
  obtain ⟨k, -, hk⟩ := hs.exists_pow_eq'
  obtain ⟨i, hi, h2⟩ := key k
  exact hmin i hi (h2 ▸ hk)

/-- Loops of `R'` lie inside loops of `R`. -/
def Refines {α : Type*} (R' R : Perm α) : Prop := ∀ x y, R'.SameCycle x y → R.SameCycle x y

theorem cut_refines {α : Type*} [Fintype α] [DecidableEq α] {R : Perm α} {a b : α}
    (h : R.SameCycle a b) : Refines (swap a b * R) R := by
  have one : ∀ x, R.SameCycle x ((swap a b * R) x) := by
    intro x
    have hx : R.SameCycle x (R x) := ⟨1, by simp⟩
    rw [Perm.mul_apply]
    by_cases h1 : R x = a
    · rw [h1, swap_apply_left]; exact (h1 ▸ hx).trans h
    · by_cases h2 : R x = b
      · rw [h2, swap_apply_right]; exact (h2 ▸ hx).trans h.symm
      · rwa [swap_apply_of_ne_of_ne h1 h2]
  intro x y hxy
  obtain ⟨k, -, rfl⟩ := hxy.exists_pow_eq'
  induction k with
  | zero => simpa using SameCycle.refl R x
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    exact (ih ⟨k, by simp⟩).trans (one _)

theorem loops_cut {α : Type*} [Fintype α] [DecidableEq α] {R : Perm α} {a b : α}
    (hab : a ≠ b) (h : R.SameCycle a b) : loops R + 1 ≤ loops (swap a b * R) := by
  classical
  have : Fintype (Quotient (SameCycle.setoid R)) := Fintype.ofFinite _
  have : Fintype (Quotient (SameCycle.setoid (swap a b * R))) := Fintype.ofFinite _
  let g : Quotient (SameCycle.setoid (swap a b * R)) → Quotient (SameCycle.setoid R) :=
    Quotient.map' id (fun x y hxy => cut_refines h x y hxy)
  have hs : Function.Surjective g := fun q => by
    induction q using Quotient.inductionOn' with
    | h x => exact ⟨Quotient.mk'' x, rfl⟩
  have hi : ¬ Function.Injective g := fun hi => by
    have : (Quotient.mk'' a : Quotient (SameCycle.setoid (swap a b * R))) = Quotient.mk'' b :=
      hi (Quotient.sound' h)
    exact cut_separates hab h (Quotient.exact' this)
  unfold loops
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_surjective_not_injective g hs hi

/-! ## Joining schedules -/

/-- Add one swap at the end of a schedule. -/
theorem extend {G : SimpleGraph V} {M : ℕ} {line : ℕ → Perm V} (h : IsSchedule G M line)
    {i j : V} (hij : G.Adj i j) : ∃ line', IsSchedule G (M + 1) line' ∧ line' 0 = line 0 ∧
      line' (M + 1) = line M * swap i j ∧
      ∀ a b, Meet G M line a b → Meet G (M + 1) line' a b := by
  refine ⟨fun t => if t ≤ M then line t else line M * swap i j, ?_, by simp, by simp, ?_⟩
  · intro t ht
    rcases Nat.lt_or_ge t M with h1 | h1
    · obtain ⟨x, y, hxy, e⟩ := h t h1
      exact ⟨x, y, hxy, by simp [h1.le, Nat.succ_le_of_lt h1, e]⟩
    · obtain rfl : t = M := by omega
      exact ⟨i, j, hij, by simp⟩
  · rintro a b ⟨t, ht, x, y, hxy, e⟩
    exact ⟨t, by omega, x, y, hxy, by simpa [ht] using e⟩

/-- Follow one schedule by another. -/
theorem join {G : SimpleGraph V} {M k : ℕ} {line : ℕ → Perm V} {q : Perm V}
    (h : IsSchedule G M line) (hq : Reach G k (line M) q) :
    ∃ line', IsSchedule G (M + k) line' ∧ line' 0 = line 0 ∧ line' (M + k) = q ∧
      ∀ a b, Meet G M line a b → Meet G (M + k) line' a b := by
  obtain ⟨l, hl, h0, rfl⟩ := hq
  have key : ∀ t ≤ k, ∃ line', IsSchedule G (M + t) line' ∧ line' 0 = line 0 ∧
      line' (M + t) = l t ∧ ∀ a b, Meet G M line a b → Meet G (M + t) line' a b := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨line, h, rfl, h0.symm, fun _ _ => id⟩
    | succ t ih =>
      intro ht
      obtain ⟨l1, h1, e1, e2, h2⟩ := ih (by omega)
      obtain ⟨i, j, hij, e⟩ := hl t (by omega)
      obtain ⟨l3, h3, e3, e4, h4⟩ := extend h1 hij
      exact ⟨l3, h3, e3.trans e1, by rw [← Nat.add_assoc, e4, e2, e],
        fun a b hab => h4 a b (h2 a b hab)⟩
  exact key k le_rfl

theorem Reach.refl (G : SimpleGraph V) (p : Perm V) : Reach G 0 p p :=
  ⟨fun _ => p, fun _ h => absurd h (Nat.not_lt_zero _), rfl, rfl⟩

theorem Reach.trans {G : SimpleGraph V} {k l : ℕ} {p q r : Perm V} (h1 : Reach G k p q)
    (h2 : Reach G l q r) : Reach G (k + l) p r := by
  obtain ⟨line, h, rfl, rfl⟩ := h1
  obtain ⟨line', h', e1, e2, -⟩ := join h h2
  exact ⟨line', h', e1, e2⟩

theorem Reach.step {G : SimpleGraph V} {k : ℕ} {p q : Perm V} (h : Reach G k p q) {i j : V}
    (hij : G.Adj i j) : Reach G (k + 1) p (q * swap i j) := by
  obtain ⟨line, h, rfl, rfl⟩ := h
  obtain ⟨line', h', e1, e2, -⟩ := extend h hij
  exact ⟨line', h', e1, e2⟩

/-- Renaming the agents does not change what can be reached. -/
theorem Reach.rename {G : SimpleGraph V} {k : ℕ} {p q : Perm V} (h : Reach G k p q)
    (r : Perm V) : Reach G k (r * p) (r * q) := by
  obtain ⟨line, h, rfl, rfl⟩ := h
  refine ⟨fun t => r * line t, fun t ht => ?_, rfl, rfl⟩
  obtain ⟨i, j, hij, e⟩ := h t ht
  exact ⟨i, j, hij, by simp only [e, mul_assoc]⟩

/-! ## A connected graph has a complete schedule -/

theorem reach_swap {G : SimpleGraph V} {i j : V} (w : G.Walk i j) :
    ∀ p : Perm V, ∃ k, Reach G k p (p * swap i j) := by
  induction w with
  | nil => intro p; exact ⟨0, by rw [swap_self, ← Perm.one_def, mul_one]; exact Reach.refl G p⟩
  | @cons i u j h w ih =>
    intro p
    by_cases h1 : i = j
    · subst h1; exact ⟨0, by rw [swap_self, ← Perm.one_def, mul_one]; exact Reach.refl G p⟩
    by_cases h2 : u = j
    · subst h2; exact ⟨1, by simpa using (Reach.refl G p).step h⟩
    obtain ⟨k, hk⟩ := ih (p * swap i u)
    refine ⟨1 + k + 1, ?_⟩
    have e : swap i j = swap i u * swap u j * swap i u := by
      ext x
      simp only [Perm.mul_apply, swap_apply_def]
      have := h.ne
      split_ifs <;> simp_all
    have := (((Reach.refl G p).step h).trans (by simpa using hk)).step h
    rw [e]
    simpa [mul_assoc] using this

theorem reach_all [Fintype V] {G : SimpleGraph V} (hG : G.Connected) (r : Perm V) :
    ∀ p : Perm V, ∃ k, Reach G k p (p * r) := by
  induction r using Perm.swap_induction_on' with
  | one => intro p; exact ⟨0, by simpa using Reach.refl G p⟩
  | mul_swap f x y _ ih =>
    intro p
    obtain ⟨k, hk⟩ := ih p
    obtain ⟨w⟩ := hG.preconnected x y
    obtain ⟨l, hl⟩ := reach_swap w (p * f)
    exact ⟨k + l, by simpa [mul_assoc] using hk.trans hl⟩

theorem exists_complete [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    ∃ M line, IsComplete G M line := by
  have key : ∀ s : Finset (V × V), ∃ M line, line 0 = 1 ∧ IsSchedule G M line ∧
      ∀ x ∈ s, x.1 ≠ x.2 → Meet G M line x.1 x.2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun _ => 1, rfl, fun _ h => absurd h (Nat.not_lt_zero _), by simp⟩
    | insert x s _ ih =>
      obtain ⟨M, line, h0, h, hs⟩ := ih
      obtain ⟨a, b⟩ := x
      by_cases hab : a = b
      · refine ⟨M, line, h0, h, fun x hx hne => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact absurd hab hne
        · exact hs x hx hne
      · obtain ⟨w⟩ := hG.preconnected a b
        obtain ⟨u, hu⟩ : ∃ u, G.Adj a u := by
          cases w with
          | nil => exact absurd rfl hab
          | cons h _ => exact ⟨_, h⟩
        obtain ⟨k, hk⟩ := reach_all hG ((line M)⁻¹ * swap u b) (line M)
        rw [mul_inv_cancel_left] at hk
        obtain ⟨l, hl, e0, e1, hm⟩ := join h hk
        refine ⟨M + k, l, e0.trans h0, hl, fun x hx hne => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · refine ⟨M + k, le_rfl, a, u, hu, ?_, ?_⟩
          · rw [e1]; exact swap_apply_of_ne_of_ne hu.ne hab
          · rw [e1]; exact swap_apply_left u b
        · exact hm _ _ (hs x hx hne)
  obtain ⟨M, line, h0, h, hm⟩ := key Finset.univ
  exact ⟨M, line, h0, h, fun a b hab => hm (a, b) (Finset.mem_univ _) hab⟩

/-- One swap never adds more than one loop. -/
theorem loops_swap_le {α : Type*} [Fintype α] [DecidableEq α] (R : Perm α) (a b : α) :
    loops (swap a b * R) ≤ loops R + 1 := by
  classical
  set R' := swap a b * R with hR'
  let T : α → Prop := fun x => R'.SameCycle x a ∨ R'.SameCycle x b
  have hT : ∀ x y, R'.SameCycle x y → T y → T x := fun x y h h1 =>
    h1.imp (fun h2 => h.trans h2) (fun h2 => h.trans h2)
  have one : ∀ x, R'.SameCycle x (R x) ∨ (T x ∧ T (R x)) := by
    intro x
    have hx : R'.SameCycle x (R' x) := ⟨1, by simp⟩
    have e : R' x = swap a b (R x) := rfl
    by_cases h1 : R x = a
    · rw [e, h1, swap_apply_left] at hx
      exact Or.inr ⟨Or.inr hx, by rw [h1]; exact Or.inl (SameCycle.refl _ _)⟩
    · by_cases h2 : R x = b
      · rw [e, h2, swap_apply_right] at hx
        exact Or.inr ⟨Or.inl hx, by rw [h2]; exact Or.inr (SameCycle.refl _ _)⟩
      · rw [e, swap_apply_of_ne_of_ne h1 h2] at hx
        exact Or.inl hx
  have key : ∀ x y, R.SameCycle x y → R'.SameCycle x y ∨ (T x ∧ T y) := by
    intro x y hxy
    obtain ⟨k, -, rfl⟩ := hxy.exists_pow_eq'
    clear hxy
    induction k with
    | zero => exact Or.inl (by simpa using SameCycle.refl R' x)
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      rcases ih with h1 | ⟨h1, h2⟩ <;> rcases one ((R ^ k) x) with h3 | ⟨h3, h4⟩
      · exact Or.inl (h1.trans h3)
      · exact Or.inr ⟨hT _ _ h1 h3, h4⟩
      · exact Or.inr ⟨h1, hT _ _ h3.symm h2⟩
      · exact Or.inr ⟨h1, h4⟩
  let A : Quotient (SameCycle.setoid R') := Quotient.mk _ a
  let g : Quotient (SameCycle.setoid R') → Option (Quotient (SameCycle.setoid R)) :=
    fun q => if q = A then none else some (Quotient.mk _ q.out)
  have hg : Function.Injective g := by
    intro q1 q2 h
    by_cases h1 : q1 = A <;> by_cases h2 : q2 = A
    · rw [h1, h2]
    · simp [g, h1, h2] at h
    · simp [g, h1, h2] at h
    · have h3 : R.SameCycle q1.out q2.out := by
        have : (Quotient.mk (SameCycle.setoid R) q1.out) = Quotient.mk _ q2.out := by
          simpa [g, h1, h2] using h
        exact Quotient.exact this
      have far : ∀ q : Quotient (SameCycle.setoid R'), q ≠ A → T q.out → R'.SameCycle q.out b := by
        intro q hq h4
        rcases h4 with h4 | h4
        · exact absurd ((Quotient.out_eq q).symm.trans (Quotient.sound h4)) hq
        · exact h4
      have h5 : R'.SameCycle q1.out q2.out := by
        rcases key _ _ h3 with h4 | ⟨h4, h5⟩
        · exact h4
        · exact (far _ h1 h4).trans (far _ h2 h5).symm
      rw [← Quotient.out_eq q1, ← Quotient.out_eq q2]
      exact Quotient.sound h5
  have := Nat.card_le_card_of_injective g hg
  rwa [Finite.card_option] at this

/-- Cutting adds exactly one loop. -/
theorem loops_cut_eq {α : Type*} [Fintype α] [DecidableEq α] {R : Perm α} {a b : α}
    (hab : a ≠ b) (h : R.SameCycle a b) : loops (swap a b * R) = loops R + 1 :=
  le_antisymm (loops_swap_le R a b) (loops_cut hab h)

omit [DecidableEq V] in
theorem loops_le [Fintype V] (R : Perm V) : loops R ≤ Fintype.card V := by
  have := Nat.card_le_card_of_surjective
    (Quotient.mk (SameCycle.setoid R)) Quotient.mk_surjective
  simpa [loops] using this

omit [DecidableEq V] in
theorem loops_pos [Fintype V] [Nonempty V] (R : Perm V) : 0 < loops R := by
  have : Nonempty (Quotient (SameCycle.setoid R)) := ⟨Quotient.mk _ (Classical.arbitrary V)⟩
  exact Nat.card_pos

omit [DecidableEq V] in
theorem loops_one [Fintype V] : loops (1 : Perm V) = Fintype.card V := by
  refine le_antisymm (loops_le _) ?_
  have := Nat.card_le_card_of_injective (Quotient.mk (SameCycle.setoid (1 : Perm V)))
    (fun x y h => sameCycle_one.mp (Quotient.exact h))
  simpa [loops] using this

/-! ## The distance when any two agents may be swapped -/

/-- Each swap changes the number of loops by at most one. -/
theorem card_le_of_reach [Fintype V] {G : SimpleGraph V} {k : ℕ} {p q : Perm V}
    (h : Reach G k p q) : Fintype.card V ≤ k + loops (q * p⁻¹) := by
  obtain ⟨line, h, rfl, rfl⟩ := h
  have key : ∀ t ≤ k, loops (line k * (line t)⁻¹) ≤ t + loops (line k * (line 0)⁻¹) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      obtain ⟨i, j, -, e⟩ := h t (by omega)
      have e1 : line k * (line (t + 1))⁻¹ =
          swap (line k i) (line k j) * (line k * (line t)⁻¹) := by
        rw [e, mul_inv_rev, swap_inv, ← mul_assoc, Equiv.mul_swap_eq_swap_mul, mul_assoc]
      rw [e1]
      have := loops_swap_le (line k * (line t)⁻¹) (line k i) (line k j)
      have := ih (by omega)
      omega
  have := key k le_rfl
  rwa [mul_inv_cancel, loops_one] at this

theorem reach_top [Fintype V] : ∀ (n : ℕ) (p q : Perm V),
    loops (q * p⁻¹) + n = Fintype.card V → Reach (⊤ : SimpleGraph V) n p q := by
  intro n
  induction n with
  | zero =>
    intro p q h
    have : q * p⁻¹ = 1 := by
      refine Equiv.ext fun x => ?_
      change (q * p⁻¹) x = x
      by_contra hx
      have := loops_cut (R := q * p⁻¹) (fun e => hx e.symm) ⟨1, by simp⟩
      have := loops_le (swap x ((q * p⁻¹) x) * (q * p⁻¹))
      omega
    rw [mul_inv_eq_one.mp this]
    exact Reach.refl _ _
  | succ n ih =>
    intro p q h
    obtain ⟨x, hx⟩ : ∃ x, (q * p⁻¹) x ≠ x := by
      by_contra hc
      push Not at hc
      have : q * p⁻¹ = 1 := Equiv.ext hc
      rw [this, loops_one] at h
      omega
    set y := (q * p⁻¹) x with hy
    have h1 := loops_cut_eq (R := q * p⁻¹) (fun e => hx e.symm : x ≠ y) ⟨1, by simp [hy]⟩
    have h2 := ih p (swap x y * q) (by rw [mul_assoc, h1]; omega)
    have h3 := h2.step (i := (swap x y * q)⁻¹ x) (j := (swap x y * q)⁻¹ y)
      (by rw [SimpleGraph.top_adj]; exact fun e => hx ((swap x y * q)⁻¹.injective e).symm)
    rw [Equiv.mul_swap_eq_swap_mul] at h3
    simpa [← mul_assoc] using h3

/-- On the complete graph, the distance is the number of agents minus the number of loops. -/
theorem swapDist_top [Fintype V] (p q : Perm V) :
    swapDist (⊤ : SimpleGraph V) p q + loops (q * p⁻¹) = Fintype.card V := by
  have h0 := loops_le (q * p⁻¹)
  have h1 := reach_top (Fintype.card V - loops (q * p⁻¹)) p q (by omega)
  have h2 : swapDist (⊤ : SimpleGraph V) p q ≤ _ := Nat.sInf_le h1
  have h3 : Reach (⊤ : SimpleGraph V) (swapDist ⊤ p q) p q :=
    Nat.sInf_mem (s := {k | Reach (⊤ : SimpleGraph V) k p q}) ⟨_, h1⟩
  have := card_le_of_reach h3
  omega

/-! ## Inserting swaps -/

theorem follow_append (w : List (V × V)) (e : V × V) :
    follow (w ++ [e]) = follow w * swap e.1 e.2 := by simp [follow]

/-- A list of edges of `G` gives a schedule. -/
theorem follow_schedule {G : SimpleGraph V} {w : List (V × V)} (hw : ∀ e ∈ w, G.Adj e.1 e.2) :
    IsSchedule G w.length fun t => follow (w.take t) := by
  intro t ht
  refine ⟨w[t].1, w[t].2, hw _ (List.getElem_mem ht), ?_⟩
  simp only
  rw [List.take_succ_eq_append_getElem ht, follow_append]

/-- Each inserted swap, wherever it goes, exchanges the final places of two agents. -/
theorem reach_of_sublist {w u : List (V × V)} (h : w.Sublist u) (hu : ∀ e ∈ u, e.1 ≠ e.2) :
    ∃ k, w.length + k = u.length ∧ Reach (⊤ : SimpleGraph V) k (follow w) (follow u) := by
  induction h with
  | slnil => exact ⟨0, rfl, Reach.refl _ _⟩
  | @cons w u e _ ih =>
    obtain ⟨k, hk, hr⟩ := ih fun x hx => hu x (List.mem_cons_of_mem _ hx)
    refine ⟨k + 1, by simp only [List.length_cons]; omega, ?_⟩
    have he : (follow u)⁻¹ e.1 ≠ (follow u)⁻¹ e.2 :=
      (follow u)⁻¹.injective.ne (hu e List.mem_cons_self)
    have h1 := hr.step ((SimpleGraph.top_adj _ _).2 he)
    have h2 : follow u * swap ((follow u)⁻¹ e.1) ((follow u)⁻¹ e.2) = follow (e :: u) := by
      have := Equiv.swap_apply_apply (follow u)⁻¹ e.1 e.2
      rw [this]; simp [follow, mul_assoc]
    rwa [h2] at h1
  | @cons_cons w u e _ ih =>
    obtain ⟨k, hk, hr⟩ := ih fun x hx => hu x (List.mem_cons_of_mem _ hx)
    refine ⟨k, by simp only [List.length_cons]; omega, ?_⟩
    simpa [follow] using hr.rename (swap e.1 e.2)

/-- Every schedule that starts at `1` is given by a list of edges. -/
theorem exists_list {G : SimpleGraph V} {M : ℕ} {line : ℕ → Perm V} (h0 : line 0 = 1)
    (h : IsSchedule G M line) : ∃ w : List (V × V), w.length = M ∧
      (∀ e ∈ w, G.Adj e.1 e.2) ∧ ∀ t ≤ M, follow (w.take t) = line t := by
  have key : ∀ m ≤ M, ∃ w : List (V × V), w.length = m ∧
      (∀ e ∈ w, G.Adj e.1 e.2) ∧ ∀ t ≤ m, follow (w.take t) = line t := by
    intro m
    induction m with
    | zero =>
      refine fun _ => ⟨[], rfl, by simp, fun t ht => ?_⟩
      obtain rfl : t = 0 := by omega
      simp [follow, h0]
    | succ m ih =>
      intro hm
      obtain ⟨w, hl, hw, he⟩ := ih (by omega)
      obtain ⟨i, j, hij, e⟩ := h m (by omega)
      refine ⟨w ++ [(i, j)], by simp [hl], ?_, fun t ht => ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hw x hx
        · obtain rfl : x = (i, j) := by simpa using hx
          exact hij
      · rcases Nat.lt_or_ge m t with h1 | h1
        · obtain rfl : t = m + 1 := by omega
          have h2 := he m le_rfl
          rw [List.take_of_length_le (by omega)] at h2
          rw [List.take_of_length_le (by simp [hl]), follow_append, h2, e]
        · rw [List.take_append_of_le_length (by omega)]
          exact he t h1
  exact key M le_rfl

/-! ## Working backwards through the marks

At a mark the prefix of the original schedule is still intact. The suffix may already
contain insertions. A new swap goes immediately after the prefix, before any other
insertions at the same moment.
-/

/-- Exchanging outgoing arrows at a and b cuts their cycle. Our earlier lemmas
are for left multiplication; this is their right multiplication form (Lemma 4). -/
theorem cut_outgoing [Fintype V] {π : Perm V} {a b : V} (hne : a ≠ b)
    (h : π.SameCycle a b) :
    ¬ (π * swap a b).SameCycle a b ∧ Refines (π * swap a b) π ∧
    loops (π * swap a b) = loops π + 1 := by
  have h' : π.SameCycle (π a) (π b) := by
    rwa [sameCycle_apply_left, sameCycle_apply_right]
  have ne := π.injective.ne hne
  have sep := cut_separates ne h'
  rw [← Equiv.mul_swap_eq_swap_mul] at sep
  refine ⟨?_, ?_, ?_⟩
  · intro hab
    have hh := sameCycle_apply_left.mpr (sameCycle_apply_right.mpr hab.symm)
    rw [Perm.mul_apply, Perm.mul_apply, swap_apply_left, swap_apply_right] at hh
    exact sep hh
  · rw [Equiv.mul_swap_eq_swap_mul]
    exact cut_refines h'
  · rw [Equiv.mul_swap_eq_swap_mul]
    exact loops_cut_eq ne h'

/-- The original edges occur in order, the prefix through t is untouched,
and the pairs already processed are separated. Each insertion has added one cycle.
Here π = q * (follow u)⁻¹ sends each final occupant to the intended occupant. -/
def Backward [Fintype V] (G : SimpleGraph V) (w : List (V × V)) (q : Perm V)
    (t : ℕ) (pairs : Finset (Sym2 V)) : Prop :=
  ∃ u : List (V × V), w.Sublist u ∧ (∀ e ∈ u, G.Adj e.1 e.2) ∧
    (∀ r ≤ t, u.take r = w.take r) ∧
    u.length + loops (q * (follow w)⁻¹) = w.length + loops (q * (follow u)⁻¹) ∧
    ∀ a b, s(a, b) ∈ pairs → ¬ (q * (follow u)⁻¹).SameCycle a b

/-- Handle one marked meeting at time t, keeping the prefix unchanged up to any r ≤ t. -/
theorem Backward.step [Fintype V] {G : SimpleGraph V} {w : List (V × V)}
    {q : Perm V} {r t : ℕ} {pairs : Finset (Sym2 V)}
    (h : Backward G w q t pairs) (hr : r ≤ t) (ht : t ≤ w.length)
    {i j : V} (he : G.Adj i j) :
    Backward G w q r (insert s(follow (w.take t) i, follow (w.take t) j) pairs) := by
  obtain ⟨u, hsub, hu, past, count, separated⟩ := h
  let p := follow (w.take t)
  let π := q * (follow u)⁻¹
  have step : ∃ v : List (V × V), w.Sublist v ∧ (∀ e ∈ v, G.Adj e.1 e.2) ∧
      (∀ k ≤ r, v.take k = w.take k) ∧
      v.length + loops (q * (follow w)⁻¹) = w.length + loops (q * (follow v)⁻¹) ∧
      ¬ (q * (follow v)⁻¹).SameCycle (p i) (p j) ∧ Refines (q * (follow v)⁻¹) π := by
    by_cases hc : π.SameCycle (p i) (p j)
    · obtain ⟨sep, ref, inc⟩ := cut_outgoing (p.injective.ne he.ne) hc
      let v := w.take t ++ (i, j) :: u.drop t
      have split : w.take t ++ u.drop t = u := by rw [← past t le_rfl, List.take_append_drop]
      -- In the fixed suffix, the two agents now take one another's routes.
      have ends : follow v = swap (p i) (p j) * follow u := by
        have old : follow u = p * follow (u.drop t) := by
          calc
            _ = follow (w.take t ++ u.drop t) := congrArg follow split.symm
            _ = _ := by simp [follow, p]
        have new : follow v = p * (swap i j * follow (u.drop t)) := by
          simp [v, p, follow]
        rw [new, ← mul_assoc, Equiv.mul_swap_eq_swap_mul, mul_assoc, ← old]
      have update : q * (follow v)⁻¹ = π * swap (p i) (p j) := by
        rw [ends, mul_inv_rev, swap_inv, ← mul_assoc]
      refine ⟨v, hsub.trans ?_, ?_, ?_, ?_, by rw [update]; exact sep,
        by rw [update]; exact ref⟩
      · exact split ▸ (List.Sublist.refl (w.take t)).append
          (List.sublist_cons_of_sublist (i,j) (List.Sublist.refl (u.drop t)))
      · intro e hmem
        rcases List.mem_append.mp hmem with h₁ | h₂
        · exact hu _ (hsub.subset (List.mem_of_mem_take h₁))
        · rcases List.mem_cons.mp h₂ with rfl | h₃
          · exact he
          · exact hu _ (List.mem_of_mem_drop h₃)
      · intro k hk
        have hkt := hk.trans hr
        dsimp only [v]
        rw [List.take_append_of_le_length (by simp; omega), List.take_take, min_eq_left hkt]
      · have len : v.length = u.length + 1 := by
          have hlen := congrArg List.length split
          simp only [v, List.length_append, List.length_cons] at hlen ⊢
          omega
        rw [update, inc, len]
        dsimp only [π]
        omega
    · exact ⟨u, hsub, hu, fun k hk => past k (hk.trans hr), count, hc, fun _ _ hxy => hxy⟩
  obtain ⟨v, hs, hv, hp, hn, sep, ref⟩ := step
  refine ⟨v, hs, hv, hp, hn, ?_⟩
  intro a b hab hcycle
  rcases Finset.mem_insert.mp hab with hpair | hprev
  · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact sep hcycle
    · exact sep hcycle.symm
  · exact separated a b hprev (ref a b hcycle)

/-- Process one chosen meeting per unordered pair. Recurse on the later marks
first, then handle an earliest mark. Ties can be broken arbitrarily. -/
theorem backwards_marks [Fintype V] {G : SimpleGraph V} {w : List (V × V)}
    (hw : ∀ e ∈ w, G.Adj e.1 e.2) (q : Perm V) (mark : Sym2 V → ℕ)
    (pairs : Finset (Sym2 V))
    (valid : ∀ z ∈ pairs, mark z ≤ w.length ∧ ∃ i j, G.Adj i j ∧
      s(follow (w.take (mark z)) i, follow (w.take (mark z)) j) = z)
    (r : ℕ) (hr : ∀ z ∈ pairs, r ≤ mark z) : Backward G w q r pairs := by
  induction pairs using Finset.strongInductionOn generalizing r with
  | _ pairs ih =>
    by_cases h : pairs.Nonempty
    · obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image pairs mark h
      obtain ⟨ht, i, j, he, eq⟩ := valid z hz
      have rest := ih (pairs.erase z) (Finset.erase_ssubset hz)
        (fun y hy => valid y (Finset.mem_of_mem_erase hy)) (mark z)
        (fun y hy => hmin y (Finset.mem_of_mem_erase hy))
      have result := rest.step (hr z hz) ht he
      rwa [eq, Finset.insert_erase hz] at result
    · exact ⟨w, List.Sublist.refl _, hw, fun _ _ => rfl, rfl, fun _ _ hm => (h ⟨_, hm⟩).elim⟩

theorem insert_aux [Fintype V] {G : SimpleGraph V} {w : List (V × V)}
    (hw : ∀ e ∈ w, G.Adj e.1 e.2) (h : IsComplete G w.length fun t => follow (w.take t))
    (q : Perm V) : ∃ u : List (V × V), w.Sublist u ∧ (∀ e ∈ u, G.Adj e.1 e.2) ∧
      follow u = q ∧ u.length = w.length + swapDist ⊤ (follow w) q := by
  classical
  let pairs := Finset.univ.filter (fun z : Sym2 V => ¬ z.IsDiag)
  have chooseMark : ∀ z : Sym2 V, ∃ t : ℕ, z ∈ pairs → t ≤ w.length ∧
      ∃ i j, G.Adj i j ∧ s(follow (w.take t) i, follow (w.take t) j) = z := by
    intro z
    induction z using Sym2.inductionOn with
    | _ a b =>
      by_cases hab : a = b
      · exact ⟨0, by simp [pairs, Sym2.mk_isDiag_iff, hab]⟩
      obtain ⟨t, ht, i, j, he, ha, hb⟩ := h.2.2 a b hab
      exact ⟨t, fun _ => ⟨ht, i, j, he, congrArg₂ Sym2.mk ha hb⟩⟩
  choose mark hmark using chooseMark
  obtain ⟨u, hs, he, -, hc, hS⟩ := backwards_marks hw q mark pairs hmark 0
    (fun _ _ => Nat.zero_le _)
  have hid : q * (follow u)⁻¹ = 1 := by
    refine Equiv.ext fun x => ?_
    let π := q * (follow u)⁻¹
    change π x = x
    by_contra hx
    exact hS x (π x) (by simp [pairs, Sym2.mk_isDiag_iff, Ne.symm hx]) ⟨1, by simp [π]⟩
  refine ⟨u, hs, he, (mul_inv_eq_one.mp hid).symm, ?_⟩
  have := swapDist_top (follow w) q
  rw [hid, loops_one] at hc
  omega

/-- No two arrangements are more than `n - 1` apart if any two agents may be swapped. -/
theorem swapDist_top_le [Fintype V] [Nonempty V] (p q : Perm V) :
    swapDist (⊤ : SimpleGraph V) p q ≤ Fintype.card V - 1 := by
  have := swapDist_top p q
  have := loops_pos (q * p⁻¹)
  omega

theorem reach_of_complete [Fintype V] {G : SimpleGraph V} {M : ℕ} {line : ℕ → Perm V}
    (h : IsComplete G M line) (q : Perm V) :
    Reach G (M + swapDist ⊤ (line M) q) 1 q := by
  obtain ⟨w, rfl, hw, he⟩ := exists_list h.1 h.2.1
  have hc : IsComplete G w.length fun t => follow (w.take t) := by
    refine ⟨by simp [follow], follow_schedule hw, fun a b hab => ?_⟩
    obtain ⟨t, ht, i, j, hij, e1, e2⟩ := h.2.2 a b hab
    exact ⟨t, ht, i, j, hij, by simpa only [he t ht] using e1, by simpa only [he t ht] using e2⟩
  obtain ⟨u, -, hu, rfl, hl⟩ := insert_aux hw hc q
  have e := he _ le_rfl
  rw [List.take_length] at e
  rw [← e, ← hl]
  exact ⟨_, follow_schedule hu, by simp [follow], by simp⟩

/-! ## The path -/

open SimpleGraph (pathGraph pathGraph_adj)

/-- The number of pairs standing in the wrong order. -/
def wrong {n : ℕ} (q : Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun x : Fin n × Fin n => x.1 < x.2 ∧ q x.2 < q x.1).card

theorem wrong_swap_le {n : ℕ} (q : Perm (Fin n)) {i j : Fin n} (hij : i.val + 1 = j.val) :
    wrong (q * swap i j) ≤ wrong q + 1 := by
  classical
  have hs : ∀ x y : Fin n, x < y → (x, y) ≠ (i, j) → swap i j x < swap i j y := by
    intro x y hxy hne
    have hne' : ¬ (x.val = i.val ∧ y.val = j.val) := fun e =>
      hne (Prod.ext (Fin.ext e.1) (Fin.ext e.2))
    rw [Fin.lt_def] at hxy ⊢
    simp only [swap_apply_def, Fin.ext_iff]
    split_ifs <;> omega
  unfold wrong
  refine le_trans (Finset.card_le_card_of_injOn (t := insert (i, j)
    ((Finset.univ.filter fun x : Fin n × Fin n => x.1 < x.2 ∧ q x.2 < q x.1).image
      fun x => (swap i j x.1, swap i j x.2))) id ?_ (Function.injective_id.injOn)) ?_
  · rintro ⟨x, y⟩ hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    obtain ⟨-, hx⟩ := hx
    simp only [id, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hne : (x, y) = (i, j)
    · exact Or.inl hne
    · exact Or.inr ⟨(swap i j x, swap i j y), ⟨hs x y hx.1 hne, hx.2⟩, by simp⟩
  · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)

theorem wrong_one {n : ℕ} : wrong (1 : Perm (Fin n)) = 0 := by
  unfold wrong
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨a, b⟩ - ⟨h1, h2⟩
  exact absurd h1 (not_lt.mpr h2.le)

theorem wrong_rev {n : ℕ} : wrong (Fin.revPerm : Perm (Fin n)) = n.choose 2 := by
  have h : (Finset.univ.filter fun x : Fin n × Fin n =>
      x.1 < x.2 ∧ Fin.revPerm x.2 < Fin.revPerm x.1) =
      Finset.univ.filter fun x : Fin n × Fin n => x.1 < x.2 := by
    ext x; simp
  unfold wrong
  rw [h, Finset.card_filter, Fintype.sum_prod_type_right]
  have : ∀ y : Fin n, (∑ x : Fin n, if x < y then 1 else 0) = y.val := by
    intro y
    rw [← Finset.card_filter]
    have : (Finset.univ.filter fun x : Fin n => x < y) = Finset.Iio y := by ext; simp
    rw [this, Fin.card_Iio]
  simp only [this]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id, Nat.choose_two_right]

theorem wrong_le_of_reach {n k : ℕ} {q : Perm (Fin n)} (h : Reach (pathGraph n) k 1 q) :
    wrong q ≤ k := by
  obtain ⟨line, h, h0, rfl⟩ := h
  have key : ∀ t ≤ k, wrong (line t) ≤ t := by
    intro t
    induction t with
    | zero => intro _; rw [h0, wrong_one]
    | succ t ih =>
      intro ht
      obtain ⟨i, j, hij, e⟩ := h t (by omega)
      have h1 := ih (by omega)
      rw [e]
      rcases pathGraph_adj.mp hij with h2 | h2
      · exact (wrong_swap_le _ h2).trans (by omega)
      · rw [swap_comm]; exact (wrong_swap_le _ h2).trans (by omega)
  exact key k le_rfl

theorem path_lower {n M : ℕ} {line : ℕ → Perm (Fin n)} (h : IsComplete (pathGraph n) M line) :
    (n - 1).choose 2 ≤ M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 := wrong_le_of_reach (reach_of_complete h Fin.revPerm)
  have h2 := swapDist_top_le (line M) Fin.revPerm
  rw [wrong_rev] at h1
  rw [Fintype.card_fin] at h2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h3 : (m + 1).choose 2 = m + m.choose 2 := by
    rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right]
  simp only [Nat.add_sub_cancel]
  omega

/-- Who is in place `i` once person `r` has taken `k` steps to the right. Person `0` never moves. -/
def who (n r k i : ℕ) : ℕ :=
  if i = 0 then 0 else if i ≤ k then r + i else if i = k + 1 then r
  else if i ≤ n - r then r + i - 1 else n - i

/-- A schedule has reached the point where person `r` has taken `k` steps. -/
def At (n r k : ℕ) : Prop :=
  ∃ M line, line 0 = 1 ∧ IsSchedule (pathGraph n) M line ∧ M + (n - r).choose 2 = (n - 1).choose 2 + k ∧
    (∀ i : Fin n, (line M i).val = who n r k i.val) ∧
    ∀ a b : Fin n, a < b → (a.val = 0 ∧ b.val ≤ r) ∨ (0 < a.val ∧ a.val < r) ∨
      (a.val = r ∧ b.val ≤ r + k) → Meet (pathGraph n) M line a b

theorem at_start {n : ℕ} (hn : 2 ≤ n) : At n 1 0 := by
  refine ⟨0, fun _ => 1, rfl, fun _ h => absurd h (Nat.not_lt_zero _), by simp, ?_, ?_⟩
  · intro i
    have := i.isLt
    simp only [Perm.coe_one, id, who]
    split_ifs <;> omega
  · intro a b hab h
    rw [Fin.lt_def] at hab
    exact ⟨0, le_rfl, a, b, pathGraph_adj.mpr (by omega), rfl, rfl⟩

theorem at_step {n r k : ℕ} (hr : 1 ≤ r) (hk : r + k + 1 < n) (h : At n r k) : At n r (k + 1) := by
  obtain ⟨M, line, h0, hl, hM, hw, hm⟩ := h
  obtain ⟨line', hl', he0, he, hm'⟩ :=
    extend hl (i := ⟨k + 1, by omega⟩) (j := ⟨k + 2, by omega⟩) (pathGraph_adj.mpr (Or.inl rfl))
  have hw' : ∀ i : Fin n, (line' (M + 1) i).val = who n r (k + 1) i.val := by
    intro i
    have hi := i.isLt
    rw [he, Perm.mul_apply, hw]
    simp only [swap_apply_def, Fin.ext_iff]
    unfold who
    split_ifs <;> simp_all <;> omega
  refine ⟨M + 1, line', he0.trans h0, hl', by omega, hw', ?_⟩
  intro a b hab h
  rw [Fin.lt_def] at hab
  by_cases hnew : a.val = r ∧ b.val = r + k + 1
  · refine ⟨M + 1, le_rfl, ⟨k + 2, by omega⟩, ⟨k + 1, by omega⟩,
      pathGraph_adj.mpr (Or.inr rfl), ?_, ?_⟩ <;>
    · apply Fin.ext
      rw [hw']
      simp [who, hnew.1, hnew.2] <;> omega
  · refine hm' a b (hm a b hab ?_)
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h.1, by omega⟩)

theorem at_next {n r : ℕ} (hr : 1 ≤ r) (hrn : r + 1 < n) (h : At n r (n - 1 - r)) :
    At n (r + 1) 0 := by
  obtain ⟨M, line, h0, hl, hM, hw, hm⟩ := h
  have hw' : ∀ i : Fin n, (line M i).val = who n (r + 1) 0 i.val := by
    intro i
    have hi := i.isLt
    rw [hw]
    unfold who
    split_ifs <;> omega
  refine ⟨M, line, h0, hl, ?_, hw', ?_⟩
  · obtain ⟨m, hm⟩ : ∃ m, n - r = m + 1 := ⟨n - r - 1, by omega⟩
    have h3 : (m + 1).choose 2 = m + m.choose 2 := by
      rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right]
    have h4 : n - (r + 1) = m := by omega
    rw [hm, h3] at hM
    rw [h4]
    omega
  · intro a b hab h
    rw [Fin.lt_def] at hab
    by_cases hnew : a.val = 0 ∧ b.val = r + 1
    · refine ⟨M, le_rfl, ⟨0, by omega⟩, ⟨1, by omega⟩, pathGraph_adj.mpr (Or.inl rfl), ?_, ?_⟩ <;>
      · apply Fin.ext
        rw [hw']
        simp [who, hnew.1, hnew.2]
    · refine hm a b hab ?_
      have hb := b.isLt
      rcases h with h | h | h
      · exact Or.inl ⟨h.1, by omega⟩
      · rcases Nat.lt_or_ge a.val r with h1 | h1
        · exact Or.inr (Or.inl ⟨h.1, h1⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · omega

theorem at_round {n r : ℕ} (hr : 1 ≤ r) (h : At n r 0) : ∀ k, r + k < n → At n r k := by
  intro k
  induction k with
  | zero => exact fun _ => h
  | succ k ih => exact fun hk => at_step hr (by omega) (ih (by omega))

theorem at_all {n : ℕ} (hn : 2 ≤ n) : ∀ r, 1 ≤ r → r < n → At n r 0 := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => exact fun _ => at_start hn
  | succ r hr ih =>
    exact fun hrn => at_next hr hrn (at_round hr (ih (by omega)) _ (by omega))

omit [DecidableEq V] in
theorem Meet.symm {G : SimpleGraph V} {M : ℕ} {line : ℕ → Perm V} {a b : V}
    (h : Meet G M line a b) : Meet G M line b a := by
  obtain ⟨t, ht, i, j, hij, h1, h2⟩ := h
  exact ⟨t, ht, j, i, hij.symm, h2, h1⟩

theorem path_upper (n : ℕ) : ∃ line, IsComplete (pathGraph n) ((n - 1).choose 2) line := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have h0 : (n - 1).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h0]
    refine ⟨fun _ => 1, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      fun a b hab => absurd (Fin.ext ?_) hab⟩
    omega
  · obtain ⟨M, line, h0, hl, hM, -, hm⟩ := at_all hn (n - 1) (by omega) (by omega)
    have h1 : n - (n - 1) = 1 := by omega
    rw [h1] at hM
    obtain rfl : M = (n - 1).choose 2 := by simpa using hM
    refine ⟨line, h0, hl, fun a b hab => ?_⟩
    rcases lt_or_gt_of_ne hab with h | h
    · exact hm a b h (by rw [Fin.lt_def] at h; omega)
    · exact (hm b a h (by rw [Fin.lt_def] at h; omega)).symm

/-! ## The theorems -/

/-- **Inserting swaps.** Let `w` be the list of edges of a complete schedule on `G`. For every
arrangement `q`, we can insert `swapDist ⊤ (follow w) q` edges of `G` into `w` so that the new
schedule ends at `q`. Here `⊤` is the complete graph. -/
theorem insert_swaps [Fintype V] {G : SimpleGraph V} {w : List (V × V)}
    (hw : ∀ e ∈ w, G.Adj e.1 e.2) (h : IsComplete G w.length fun t => follow (w.take t))
    (q : Perm V) : ∃ u : List (V × V), w.Sublist u ∧ (∀ e ∈ u, G.Adj e.1 e.2) ∧
      follow u = q ∧ u.length = w.length + swapDist ⊤ (follow w) q :=
  insert_aux hw h q

/-- `insert_swaps` is the best possible: if swaps are inserted into `w` to give `u`, there are at
least `swapDist ⊤ (follow w) (follow u)` of them. -/
theorem insert_swaps_min {G : SimpleGraph V} {w u : List (V × V)} (h : w.Sublist u)
    (hu : ∀ e ∈ u, G.Adj e.1 e.2) :
    w.length + swapDist ⊤ (follow w) (follow u) ≤ u.length := by
  obtain ⟨k, hk, hr⟩ := reach_of_sublist h fun e he => (hu e he).ne
  have : swapDist ⊤ (follow w) (follow u) ≤ k := Nat.sInf_le hr
  omega

/-- **Theorem 5.** The least number of insertions needed to reach `q` is `n - c`.
The permutation `q * (follow w)⁻¹` sends each agent to the agent who should occupy
its final vertex. The cycle count `loops` includes fixed points. -/
theorem min_insertions [Fintype V] {G : SimpleGraph V} {w : List (V × V)}
    (hw : ∀ e ∈ w, G.Adj e.1 e.2) (h : IsComplete G w.length fun t => follow (w.take t))
    (q : Perm V) :
    IsLeast {k : ℕ | ∃ u : List (V × V), w.Sublist u ∧ (∀ e ∈ u, G.Adj e.1 e.2) ∧
      follow u = q ∧ u.length = w.length + k}
      (Fintype.card V - loops (q * (follow w)⁻¹)) := by
  have hd : swapDist ⊤ (follow w) q = Fintype.card V - loops (q * (follow w)⁻¹) := by
    have := swapDist_top (follow w) q
    omega
  rw [← hd]
  refine ⟨insert_swaps hw h q, ?_⟩
  rintro k ⟨u, hsub, hu, hend, hlen⟩
  have lower := insert_swaps_min hsub hu
  rw [hend, hlen] at lower
  exact Nat.le_of_add_le_add_left lower

/-- If any two agents may be swapped, no two arrangements are more than `n - 1` swaps apart. So
`insert_swaps` never inserts more than `n - 1` swaps. -/
theorem swapDist_complete_le [Fintype V] [Nonempty V] (p q : Perm V) :
    swapDist (⊤ : SimpleGraph V) p q ≤ Fintype.card V - 1 :=
  swapDist_top_le p q

/-- A complete schedule with `M` swaps bounds the distance from its start to every arrangement. -/
theorem swapDist_le [Fintype V] {G : SimpleGraph V} {M : ℕ} {line : ℕ → Perm V}
    (h : IsComplete G M line) (q : Perm V) :
    swapDist G 1 q ≤ M + swapDist ⊤ (line M) q :=
  Nat.sInf_le (reach_of_complete h q)

/-- On a connected graph with `n` vertices, the swap diameter is at most `SAC G + (n - 1)`. -/
theorem swapDiam_le_SAC [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    swapDiam G ≤ SAC G + (Fintype.card V - 1) := by
  have := hG.nonempty
  obtain ⟨line, h⟩ : ∃ line, IsComplete G (SAC G) line := Nat.sInf_mem (exists_complete hG)
  refine Finset.sup_le fun x _ => ?_
  have h1 := (reach_of_complete h (x.1⁻¹ * x.2)).rename x.1
  rw [mul_one, mul_inv_cancel_left] at h1
  have h2 : swapDist G x.1 x.2 ≤ _ := Nat.sInf_le h1
  exact h2.trans (Nat.add_le_add_left (swapDist_top_le _ _) _)

/-- The serial acquaintance time of the path on `n` vertices is `(n - 1).choose 2`. -/
theorem SAC_pathGraph (n : ℕ) : SAC (SimpleGraph.pathGraph n) = (n - 1).choose 2 :=
  IsLeast.csInf_eq ⟨path_upper n, fun _ ⟨_, h⟩ => path_lower h⟩

end SerialAcquaintance
