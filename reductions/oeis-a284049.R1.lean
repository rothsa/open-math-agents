import OMAStatements.S_oeis_a284049

-- Reduction oeis-a284049.R1 of A284049: a(n) is the smallest positive integer not already in the sequence such that a(n) + a(n-1) is a prime power, with a(1) = 1.
-- Credit: @rothsa
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Idea: injectivity is proved here outright. For surjectivity, if K is the least value never used
-- and all of 1..K-1 are used by step N, then no later term x can have x + K a prime power (the
-- greedy rule would pick K next). So p - K is never used after step N for every prime p > K:
-- the never-used values are at least as dense as the primes. H1 (the never-used values are
-- sparse, density at most 1/(log₂ Y + 2) along arbitrarily large Y) and H2 (a Chebyshev-type lower bound for the prime counting
-- function) then contradict each other.

namespace OMA.R_oeis_a284049_R1

open OMA.S_oeis_a284049 Classical

/-- For arbitrarily large `Y`, at most `Y / (log₂ Y + 2)` of the integers `1 ≤ v ≤ Y` never occur
in the sequence. -/
def H1 : Prop :=
  ∀ Y0 : ℕ, ∃ Y ≥ Y0,
    ((Finset.Icc 1 Y).filter (fun v => ∀ i, 1 ≤ i → a i ≠ v)).card * (Nat.log 2 Y + 2) ≤ Y

/-- A Chebyshev-type lower bound: `π(Y) - C` eventually exceeds `Y / (log₂ Y + 2)`, for each `C`. -/
def H2 : Prop :=
  ∀ C : ℕ, ∃ Y0 : ℕ, ∀ Y ≥ Y0,
    Y + C * (Nat.log 2 Y + 2) < Nat.primeCounting Y * (Nat.log 2 Y + 2)

lemma next_nonempty (L : List ℕ) :
    ∃ m, 0 < m ∧ m ∉ L ∧ IsPrimePow (m + L.getLastD 0) := by
  set t := L.sum + L.getLastD 0 + 1 with ht
  have h2 : t < 2 ^ t := Nat.lt_two_pow_self
  refine ⟨2 ^ t - L.getLastD 0, by omega, ?_, ?_⟩
  · intro hm
    have := List.le_sum_of_mem hm
    omega
  · rw [Nat.sub_add_cancel (by omega)]
    exact ⟨2, t, Nat.prime_two.prime, by omega, rfl⟩

lemma next_spec (L : List ℕ) :
    0 < next L ∧ next L ∉ L ∧ IsPrimePow (next L + L.getLastD 0) :=
  Nat.sInf_mem (next_nonempty L)

lemma next_le (L : List ℕ) {m : ℕ} (h0 : 0 < m) (h1 : m ∉ L)
    (h2 : IsPrimePow (m + L.getLastD 0)) : next L ≤ m :=
  Nat.sInf_le ⟨h0, h1, h2⟩

lemma terms_succ (n : ℕ) : terms (n + 1) = terms n ++ [next (terms n)] := rfl

lemma a_succ (n : ℕ) : a (n + 1) = (terms n).getLastD 0 := by simp [a]

lemma a_succ_succ (n : ℕ) : a (n + 2) = next (terms n) := by
  rw [a_succ, terms_succ]
  simp

lemma a_one : a 1 = 1 := by simp [a, terms]

lemma terms_prefix {m n : ℕ} (h : m ≤ n) : terms m <+: terms n := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (by rw [terms_succ]; exact List.prefix_append _ _)

lemma mem_terms_a (i : ℕ) : a (i + 1) ∈ terms i := by
  cases i with
  | zero => simp [a_one, terms]
  | succ n => rw [a_succ_succ, terms_succ]; simp

lemma mem_terms {x j : ℕ} (h : x ∈ terms j) : ∃ i, 1 ≤ i ∧ i ≤ j + 1 ∧ a i = x := by
  induction j with
  | zero =>
    simp [terms] at h
    exact ⟨1, le_refl _, le_refl _, by rw [a_one, h]⟩
  | succ j ih =>
    rw [terms_succ, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · obtain ⟨i, h1, h2, h3⟩ := ih h
      exact ⟨i, h1, by omega, h3⟩
    · exact ⟨j + 2, by omega, le_refl _, by rw [a_succ_succ, h]⟩

/-- The greedy rule is forced to pick `K` when everything below `K` is used. -/
lemma next_eq_of_forced (L : List ℕ) {K : ℕ} (hK0 : 0 < K)
    (hsub : ∀ v, 1 ≤ v → v < K → v ∈ L) (hK : K ∉ L)
    (hpp : IsPrimePow (K + L.getLastD 0)) : next L = K := by
  apply le_antisymm (next_le L hK0 hK hpp)
  by_contra hlt
  push_neg at hlt
  obtain ⟨h0, h1, -⟩ := next_spec L
  exact h1 (hsub _ h0 hlt)

lemma injective_part : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = m := by
  have key : ∀ n m : ℕ, 1 ≤ n → n < m → a n ≠ a m := by
    intro n m hn hnm he
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hmem : a (n' + 1) ∈ terms m' := (terms_prefix (by omega)).subset (mem_terms_a n')
    rw [he, a_succ_succ] at hmem
    exact (next_spec _).2.1 hmem
  intro n m hn hm he
  rcases lt_trichotomy n m with h | h | h
  · exact absurd he (key n m hn h)
  · exact h
  · exact absurd he.symm (key m n hm h)

lemma primeCounting_eq_card (Y : ℕ) :
    Nat.primeCounting Y = ((Finset.range (Y + 1)).filter Nat.Prime).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

lemma step (h1 : H1) (h2 : H2) (K : ℕ) (hK : 1 ≤ K) (N : ℕ)
    (hN : ∀ v, 1 ≤ v → v < K → v ∈ terms N) : ∃ j, K ∈ terms j := by
  by_contra hne
  push_neg at hne
  have key : ∀ i, N + 1 ≤ i → ¬ IsPrimePow (K + a i) := by
    intro i hi hpp
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [a_succ] at hpp
    have hsub : ∀ v, 1 ≤ v → v < K → v ∈ terms j := fun v h1 h2 =>
      (terms_prefix (by omega)).subset (hN v h1 h2)
    have hforce := next_eq_of_forced (terms j) (by omega) hsub (hne j) hpp
    apply hne (j + 1)
    rw [terms_succ, hforce]
    simp
  obtain ⟨Y0, hY0⟩ := h2 (N + K)
  obtain ⟨Y, hY, hmiss⟩ := h1 Y0
  set Miss := (Finset.Icc 1 Y).filter (fun v => ∀ i, 1 ≤ i → a i ≠ v) with hMiss
  set P := (Finset.range (Y + 1)).filter Nat.Prime with hP
  have hsplit : P.card = (P.filter (fun p => p ≤ K)).card + (P.filter (fun p => ¬ p ≤ K)).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hsmall : (P.filter (fun p => p ≤ K)).card ≤ K := by
    have : P.filter (fun p => p ≤ K) ⊆ Finset.Icc 1 K := by
      intro p hp
      simp only [hP, Finset.mem_filter, Finset.mem_range] at hp
      simp only [Finset.mem_Icc]
      exact ⟨hp.1.2.one_lt.le, hp.2⟩
    simpa using Finset.card_le_card this
  have hbig : (P.filter (fun p => ¬ p ≤ K)).card ≤ Miss.card + N := by
    have hmap : ∀ p ∈ P.filter (fun p => ¬ p ≤ K), p - K ∈ Miss ∪ (Finset.Icc 1 N).image a := by
      intro p hp
      rw [hP, Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hp
      obtain ⟨⟨hpY, hpr⟩, hpK⟩ := hp
      rw [Finset.mem_union, hMiss, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      by_cases hall : ∀ i, 1 ≤ i → a i ≠ p - K
      · left
        exact ⟨⟨by omega, by omega⟩, hall⟩
      · right
        push_neg at hall
        obtain ⟨i, hi1, hi⟩ := hall
        refine ⟨i, Finset.mem_Icc.mpr ⟨hi1, ?_⟩, hi⟩
        by_contra hiN
        apply key i (by omega)
        rw [hi, Nat.add_sub_cancel' (by omega)]
        exact hpr.isPrimePow
    have hinj : Set.InjOn (fun p => p - K) (P.filter (fun p => ¬ p ≤ K)) := by
      intro p hp q hq hpq
      have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      have hq' := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
      simp only at hpq
      omega
    calc (P.filter (fun p => ¬ p ≤ K)).card
        ≤ (Miss ∪ (Finset.Icc 1 N).image a).card :=
          Finset.card_le_card_of_injOn _ (fun p hp => hmap p hp) hinj
      _ ≤ Miss.card + ((Finset.Icc 1 N).image a).card := Finset.card_union_le _ _
      _ ≤ Miss.card + (Finset.Icc 1 N).card := Nat.add_le_add_left Finset.card_image_le _
      _ = Miss.card + N := by simp
  have hpi : Nat.primeCounting Y ≤ K + Miss.card + N := by
    rw [primeCounting_eq_card, ← hP]
    omega
  have hlt := hY0 Y hY
  have hmul := Nat.mul_le_mul_right (Nat.log 2 Y + 2) hpi
  have e : (K + Miss.card + N) * (Nat.log 2 Y + 2)
      = Miss.card * (Nat.log 2 Y + 2) + (N + K) * (Nat.log 2 Y + 2) := by ring
  omega

lemma covers (h1 : H1) (h2 : H2) : ∀ k, ∃ N, ∀ v, 1 ≤ v → v ≤ k → v ∈ terms N := by
  intro k
  induction k with
  | zero => exact ⟨0, fun v h1 h2 => by omega⟩
  | succ k ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨j, hj⟩ := step h1 h2 (k + 1) (by omega) N (fun v h1 h2 => hN v h1 (by omega))
    refine ⟨max N j, fun v hv1 hv2 => ?_⟩
    rcases Nat.lt_or_ge v (k + 1) with h | h
    · exact (terms_prefix (le_max_left N j)).subset (hN v hv1 (by omega))
    · have : v = k + 1 := by omega
      subst this
      exact (terms_prefix (le_max_right N j)).subset hj

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a284049.main := by
  intro h1 h2
  refine ⟨injective_part, ?_⟩
  intro k hk
  obtain ⟨N, hN⟩ := covers h1 h2 k
  obtain ⟨i, hi1, -, hi⟩ := mem_terms (hN k hk (le_refl k))
  exact ⟨i, hi1, hi⟩

end OMA.R_oeis_a284049_R1
