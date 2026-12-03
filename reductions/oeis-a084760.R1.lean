import OMAStatements.S_oeis_a084760

-- Reduction oeis-a084760.R1 of A084760: Squarefree numbers in ascending order such that the difference of successive terms is unique. a(m) - a(m-1) = a(k) - a(k-1) iff m
-- Credit: @rothsa
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The greedy rule makes all gaps distinct. If a gap `u` never occurs, then at every step `n` with
`a n + u` squarefree the candidate `a n + u` is eligible, so the greedy gap at that step is a fresh
number `< u`; distinct gaps allow only finitely many such steps. Hence the conjecture follows from
(H1) existence of the greedy sequence and (H2) for every shift `u > 0`, the greedy sequence
satisfies `Squarefree (a n + u)` for infinitely many `n`.
-/

namespace OMA.R_oeis_a084760_R1

open OMA.S_oeis_a084760

/-- The greedy sequence exists. -/
def H1 : Prop := ∃ a : ℕ → ℕ, IsGreedy a

/-- Along the greedy sequence, every positive shift `a n + u` is squarefree infinitely often. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsGreedy a → ∀ u : ℕ, 0 < u → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ Squarefree (a n + u)

lemma gap_mem_used (a : ℕ → ℕ) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    a (i + 1) - a i ∈ usedDiffs a j := by
  unfold usedDiffs
  refine Finset.mem_image.mpr ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  simp

lemma gap_injOn (a : ℕ → ℕ) (hg : IsGreedy a) :
    Set.InjOn (fun n => a (n + 1) - a n) {n | 1 ≤ n} := by
  have key : ∀ i j : ℕ, 1 ≤ i → i < j → a (i + 1) - a i ≠ a (j + 1) - a j := by
    intro i j hi hij h
    have h1 := ((hg.2 j (by omega)).1).2.2
    rw [← h] at h1
    exact h1 (gap_mem_used a hi hij)
  intro i hi j hj h
  simp only [Set.mem_setOf_eq] at hi hj
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (key i j hi hlt)
  · exact heq
  · exact absurd h.symm (key j i hj hgt)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a084760.main := by
  rintro ⟨a, hg⟩ h2
  refine ⟨a, hg, ?_⟩
  intro u hu
  by_contra hmiss
  push_neg at hmiss
  set B : Set ℕ := {n | 1 ≤ n ∧ Squarefree (a n + u)} with hBdef
  have hBinf : B.Infinite := by
    refine Set.infinite_of_forall_exists_gt ?_
    intro N
    obtain ⟨n, hn, hsq⟩ := h2 a hg u hu (N + 1)
    exact ⟨n, ⟨by omega, hsq⟩, by omega⟩
  have hinj : Set.InjOn (fun n => a (n + 1) - a n) B :=
    (gap_injOn a hg).mono (fun n hn => hn.1)
  have himg : (fun n => a (n + 1) - a n) '' B ⊆ Set.Iio u := by
    rintro _ ⟨n, ⟨hn1, hsq⟩, rfl⟩
    obtain ⟨⟨hlt, -, -⟩, hmin⟩ := hg.2 n hn1
    have hnotused : u ∉ usedDiffs a n := by
      intro hmem
      unfold usedDiffs at hmem
      obtain ⟨k, hk, hk'⟩ := Finset.mem_image.mp hmem
      exact hmiss k (Finset.mem_Icc.mp hk).1 hk'
    have helig : eligible a n (a n + u) := ⟨by omega, hsq, by simpa using hnotused⟩
    have hle := hmin _ helig
    have hne := hmiss (n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hne
    simp only [Set.mem_Iio]
    omega
  exact (hBinf.image hinj) ((Set.finite_Iio u).subset himg)

end OMA.R_oeis_a084760_R1
