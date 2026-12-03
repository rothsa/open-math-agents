import OMAStatements.S_oeis_a084760

-- Reduction oeis-a084760.R2 of A084760: Squarefree numbers in ascending order such that the difference of successive terms is unique. a(m) - a(m-1) = a(k) - a(k-1) iff m
-- Credit: @rothsa
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
After `n` terms the greedy sequence has used `n - 1` distinct positive gaps whose sum is
`a n - 2`. Hence `a n = 2 + n(n-1)/2` holds exactly when the used gaps are `{1, …, n-1}`
(no holes). Numerically this holds for about 70% of all `n ≤ 8479`, with never more than
8 consecutive misses. If it holds for infinitely many `n`, every positive integer is a gap.

H1: the greedy sequence exists.
H2: along the greedy sequence, `a n = 2 + n(n-1)/2` for infinitely many `n`.
-/

namespace OMA.R_oeis_a084760_R2

open OMA.S_oeis_a084760 Finset

/-- The greedy sequence exists. -/
def H1 : Prop := ∃ a : ℕ → ℕ, IsGreedy a

/-- The greedy sequence returns to the triangular value `2 + n(n-1)/2` infinitely often. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsGreedy a → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ a n = 2 + n * (n - 1) / 2

lemma sum_ge (s : Finset ℕ) (h : ∀ x ∈ s, 0 < x) :
    ∑ i ∈ range s.card, (i + 1) ≤ ∑ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert b t hlt ih =>
    have hb : b ∉ t := fun hm => lt_irrefl b (hlt b hm)
    have hpos : ∀ x ∈ t, 0 < x := fun x hx => h x (mem_insert_of_mem hx)
    have hsub : t ⊆ Ico 1 b := fun x hx => mem_Ico.mpr ⟨hpos x hx, hlt x hx⟩
    have hcard : t.card ≤ b - 1 := by
      have := card_le_card hsub
      simpa using this
    have hb0 : 0 < b := h b (mem_insert_self b t)
    rw [card_insert_of_notMem hb, sum_insert hb, sum_range_succ]
    have := ih hpos
    omega

lemma sum_ge_avoid (s : Finset ℕ) (h : ∀ x ∈ s, 0 < x) (r : ℕ) (hr : 0 < r)
    (hrs : r ∉ s) (hrc : r ≤ s.card) :
    ∑ i ∈ range s.card, (i + 1) + 1 ≤ ∑ x ∈ s, x := by
  classical
  let f : ℕ → ℕ := fun x => if x < r then x else x - 1
  have hinj : Set.InjOn f s := by
    intro x hx y hy hxy
    have hxr : x ≠ r := fun e => hrs (e ▸ hx)
    have hyr : y ≠ r := fun e => hrs (e ▸ hy)
    simp only [f] at hxy
    split_ifs at hxy <;> omega
  have hcard : (s.image f).card = s.card := card_image_of_injOn hinj
  have hpos : ∀ y ∈ s.image f, 0 < y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have hxr : x ≠ r := fun e => hrs (e ▸ hx)
    have := h x hx
    simp only [f]; split_ifs <;> omega
  have h1 := sum_ge (s.image f) hpos
  rw [hcard, sum_image hinj] at h1
  have hbig : ∃ x ∈ s, r < x := by
    by_contra hno
    push Not at hno
    have hsub : s ⊆ Ico 1 r := by
      intro x hx
      have := hno x hx
      have hxr : x ≠ r := fun e => hrs (e ▸ hx)
      exact mem_Ico.mpr ⟨h x hx, by omega⟩
    have := card_le_card hsub
    simp at this
    omega
  obtain ⟨x0, hx0, hx0r⟩ := hbig
  have hpt : ∀ x ∈ s, f x ≤ x := by
    intro x _; simp only [f]; split_ifs <;> omega
  have hlt : ∑ x ∈ s, f x < ∑ x ∈ s, x := by
    apply sum_lt_sum hpt
    exact ⟨x0, hx0, by simp only [f]; split_ifs <;> omega⟩
  omega

lemma tri (m : ℕ) : 2 * ∑ i ∈ range m, (i + 1) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ k ih => rw [sum_range_succ, mul_add, ih]; ring

section greedy

variable (a : ℕ → ℕ) (hg : IsGreedy a)
include hg

lemma step_lt (n : ℕ) (hn : 1 ≤ n) : a n < a (n + 1) := ((hg.2 n hn).1).1

lemma gaps_inj (n : ℕ) : Set.InjOn (fun k => a k - a (k - 1)) (Icc 2 n) := by
  have key : ∀ i j : ℕ, 2 ≤ i → i < j → a i - a (i - 1) ≠ a j - a (j - 1) := by
    intro i j hi hij h
    have h1 := ((hg.2 (j - 1) (by omega)).1).2.2
    rw [show j - 1 + 1 = j by omega, ← h] at h1
    apply h1
    unfold usedDiffs
    exact mem_image.mpr ⟨i, mem_Icc.mpr ⟨hi, by omega⟩, rfl⟩
  intro i hi j hj h
  simp only [coe_Icc, Set.mem_Icc] at hi hj
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (key i j hi.1 hlt)
  · exact heq
  · exact absurd h.symm (key j i hj.1 hgt)

lemma gaps_sum (n : ℕ) (hn : 1 ≤ n) : ∑ k ∈ Icc 2 n, (a k - a (k - 1)) + 2 = a n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hg.1]
    · have hI : Icc 2 (k + 1) = insert (k + 1) (Icc 2 k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnot : k + 1 ∉ Icc 2 k := by simp
      rw [hI, sum_insert hnot]
      have := ih hk
      have := step_lt a hg k hk
      simp only [Nat.add_sub_cancel]
      omega

end greedy

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a084760.main := by
  rintro ⟨a, hg⟩ h2
  refine ⟨a, hg, ?_⟩
  intro r hr
  by_contra hmiss
  push Not at hmiss
  obtain ⟨n, hn, htri⟩ := h2 a hg (r + 1)
  set s := usedDiffs a n with hs
  have hcard : s.card = n - 1 := by
    rw [hs, usedDiffs, card_image_of_injOn (gaps_inj a hg n)]
    simp
  have hsum : ∑ x ∈ s, x + 2 = a n := by
    rw [hs, usedDiffs, sum_image (gaps_inj a hg n)]
    exact gaps_sum a hg n (by omega)
  have hpos : ∀ x ∈ s, 0 < x := by
    intro x hx
    rw [hs, usedDiffs] at hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    have hk' := mem_Icc.mp hk
    have := step_lt a hg (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at this
    omega
  have hrs : r ∉ s := by
    intro hx
    rw [hs, usedDiffs] at hx
    obtain ⟨k, hk, hk'⟩ := mem_image.mp hx
    exact hmiss k (mem_Icc.mp hk).1 hk'
  have hbound := sum_ge_avoid s hpos r hr hrs (by omega)
  have ht := tri s.card
  rw [hcard] at hbound ht
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at ht htri hbound
  rw [mul_comm (m + 1) m] at htri
  omega

end OMA.R_oeis_a084760_R2
