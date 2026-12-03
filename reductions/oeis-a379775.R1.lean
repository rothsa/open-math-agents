import OMAStatements.S_oeis_a379775

-- Reduction oeis-a379775.R1 of A379775: a(1) = 2. For n > 1, a(n) = smallest prime factor of c=2*a(n-1)-1 that is not in {a(1), ..., a(n-1)}; if all prime factors of c ar
-- Credit: @rothsa
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Unconditionally proved here: every step of the greedy rule is well defined (an Euler-theorem
-- argument modulo (m+1) * (product of the odd used numbers) gives a candidate 2^k*m+1 with a
-- new prime factor), so every term is prime and no term repeats (a is injective on n ≥ 1).
-- Moreover, if a(n) is such that the FIRST candidate 2*a(n)-1 is divisible by a prime q that has
-- not been used yet, then a(n+1) ≤ q. So a prime q that never appears can divide 2*a(n)-1 only
-- finitely often (the a(n+1) would be infinitely many distinct numbers below q).
-- The two hypotheses say that a prime q that never appears has a first hit (H1) and that every
-- hit is followed by a later one (H2). Both follow from the conjecture (by Dirichlet), so
-- nothing false is assumed.

namespace OMA.R_oeis_a379775_R1

open OMA.S_oeis_a379775

/-- An odd prime that never occurs in the sequence divides some first candidate `2*a(n)-1`. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → (∀ n, 1 ≤ n → a n ≠ q) → ∃ n, 1 ≤ n ∧ q ∣ 2 * a n - 1

/-- For an odd prime that never occurs in the sequence, every index `n` with
`q ∣ 2*a(n)-1` is followed by a later such index. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → (∀ n, 1 ≤ n → a n ≠ q) →
    ∀ n, 1 ≤ n → q ∣ 2 * a n - 1 → ∃ m, n < m ∧ q ∣ 2 * a m - 1

lemma exists_new (S : Finset ℕ) (x : ℕ) (hx : 2 ≤ x) :
    ∃ k q, q.Prime ∧ q ∣ 2 ^ k * (2 * x - 2) + 1 ∧ q ∉ S := by
  set m := 2 * x - 2 with hm
  have hm1 : 1 ≤ m := by omega
  set A := ∏ p ∈ S.filter Odd, p with hA
  have hAodd : Odd A := by
    rw [hA]
    exact Finset.prod_induction _ Odd (fun _ _ h1 h2 => h1.mul h2) odd_one
      (fun p hp => (Finset.mem_filter.mp hp).2)
  have hm1odd : Odd (m + 1) := ⟨x - 1, by omega⟩
  set M := (m + 1) * A with hM
  have hModd : Odd M := hm1odd.mul hAodd
  have hcop : Nat.Coprime 2 M := (Nat.coprime_two_left).mpr hModd
  set k := Nat.totient M with hk
  have hMpos : 0 < M := hModd.pos
  have hkpos : 0 < k := Nat.totient_pos.mpr hMpos
  have hmod : 2 ^ k ≡ 1 [MOD M] := Nat.ModEq.pow_totient hcop
  have hmod2 : m + 1 ≡ 2 ^ k * m + 1 [MOD M] := by
    have := (hmod.mul_right m).add_right 1
    simpa [one_mul] using this.symm
  have hle : m + 1 ≤ 2 ^ k * m + 1 := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    nlinarith
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hmod2
  have hc : 2 ^ k * m + 1 = (m + 1) * (1 + A * t) := by
    have : 2 ^ k * m + 1 = (m + 1) + M * t := by omega
    rw [this, hM]; ring
  have htpos : 1 ≤ t := by
    by_contra h0
    have h0' : t = 0 := by omega
    rw [h0'] at hc
    have h2 : 2 ^ k * m = 1 * m := by simpa using hc
    have h3 : 2 ^ k = 1 := Nat.eq_of_mul_eq_mul_right (by omega) h2
    have : k = 0 := by
      rcases Nat.pow_eq_one.mp h3 with h | h
      · omega
      · exact h
    omega
  have hApos : 0 < A := hAodd.pos
  have hd : 1 < 1 + A * t := by nlinarith
  set r := Nat.minFac (1 + A * t) with hr
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have hrd : r ∣ 1 + A * t := Nat.minFac_dvd _
  have hrc : r ∣ 2 ^ k * m + 1 := by
    rw [hc]; exact Dvd.dvd.mul_left hrd _
  refine ⟨k, r, hrp, hrc, ?_⟩
  intro hrS
  have hcodd : Odd (2 ^ k * m + 1) :=
    ((Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_right m).add_one
  have hr2 : r ≠ 2 := by
    rintro h2
    rw [h2] at hrc
    exact (Nat.not_even_iff_odd.mpr hcodd) (even_iff_two_dvd.mpr hrc)
  have hrA : r ∣ A := by
    rw [hA]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hrS, hrp.odd_of_ne_two hr2⟩)
  have h1 : r ∣ 1 := (Nat.dvd_add_left (Dvd.dvd.mul_right hrA t)).mp hrd
  exact hrp.one_lt.ne' (Nat.dvd_one.mp h1)

lemma next_spec (S : Finset ℕ) (x : ℕ) (hx : 2 ≤ x) :
    (next S x).Prime ∧ next S x ∉ S := by
  obtain ⟨k, q, hq⟩ := exists_new S x hx
  have hne : {k : ℕ | ∃ q, q.Prime ∧ q ∣ 2 ^ k * (2 * x - 2) + 1 ∧ q ∉ S}.Nonempty :=
    ⟨k, q, hq⟩
  obtain ⟨q', hq'⟩ := Nat.sInf_mem hne
  have hne2 : {p | p.Prime ∧ p ∣ 2 ^ (sInf {k : ℕ | ∃ q, q.Prime ∧
      q ∣ 2 ^ k * (2 * x - 2) + 1 ∧ q ∉ S}) * (2 * x - 2) + 1 ∧ p ∉ S}.Nonempty := ⟨q', hq'⟩
  have h := Nat.sInf_mem hne2
  unfold next
  exact ⟨h.1, h.2.2⟩

lemma next_le (S : Finset ℕ) (x q : ℕ) (hx : 1 ≤ x) (hq : q.Prime) (hqd : q ∣ 2 * x - 1)
    (hqS : q ∉ S) : next S x ≤ q := by
  have he : 2 ^ 0 * (2 * x - 2) + 1 = 2 * x - 1 := by
    simp only [pow_zero, one_mul]; omega
  have h0 : sInf {k : ℕ | ∃ q, q.Prime ∧ q ∣ 2 ^ k * (2 * x - 2) + 1 ∧ q ∉ S} = 0 := by
    apply Nat.sInf_eq_zero.mpr
    left
    exact ⟨q, hq, he ▸ hqd, hqS⟩
  unfold next
  rw [h0]
  exact Nat.sInf_le ⟨hq, he ▸ hqd, hqS⟩

lemma terms_succ (n : ℕ) :
    terms (n + 1) = terms n ++ [next (terms n).toFinset ((terms n).getLastD 0)] := rfl

lemma a_succ (n : ℕ) : a (n + 1) = (terms n).getLastD 0 := by
  simp [a]

lemma a_succ_succ (n : ℕ) : a (n + 2) = next (terms n).toFinset (a (n + 1)) := by
  rw [a_succ, a_succ, terms_succ]
  simp

lemma a_mem (n : ℕ) : a (n + 1) ∈ terms n := by
  cases n with
  | zero => simp [a, terms]
  | succ m => rw [a_succ, terms_succ]; simp

lemma terms_mono {n m : ℕ} (h : n ≤ m) : ∀ p ∈ terms n, p ∈ terms m := by
  induction h with
  | refl => exact fun p hp => hp
  | step _ ih =>
    intro p hp
    rw [terms_succ]
    exact List.mem_append_left _ (ih p hp)

lemma mem_terms (n : ℕ) : ∀ p ∈ terms n, ∃ i, 1 ≤ i ∧ a i = p := by
  induction n with
  | zero =>
    intro p hp
    simp [terms] at hp
    exact ⟨1, le_rfl, by simp [a, terms, hp]⟩
  | succ m ih =>
    intro p hp
    rw [terms_succ, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | hp
    · exact ih p hp
    · refine ⟨m + 2, by omega, ?_⟩
      rw [a_succ_succ, hp, a_succ]

lemma terms_prime (n : ℕ) : ∀ p ∈ terms n, p.Prime := by
  induction n with
  | zero =>
    intro p hp
    simp [terms] at hp
    rw [hp]
    exact Nat.prime_two
  | succ m ih =>
    intro p hp
    rw [terms_succ, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | hp
    · exact ih p hp
    · rw [hp, ← a_succ]
      exact (next_spec _ _ (ih _ (a_mem m)).two_le).1

lemma a_not_mem (m : ℕ) : a (m + 2) ∉ terms m := by
  rw [a_succ_succ]
  have h := (next_spec (terms m).toFinset (a (m + 1)) (terms_prime m _ (a_mem m)).two_le).2
  simpa using h

lemma a_inj {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  intro h
  apply a_not_mem m
  rw [← h]
  exact terms_mono (by omega) _ (a_mem l)

lemma hit_lt (q n : ℕ) (hq : q.Prime) (hnever : ∀ n, 1 ≤ n → a n ≠ q) (hn : 1 ≤ n)
    (hd : q ∣ 2 * a n - 1) : a (n + 1) < q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hqS : q ∉ (terms m).toFinset := by
    rw [List.mem_toFinset]
    intro hm
    obtain ⟨i, h1, h3⟩ := mem_terms m q hm
    exact hnever i h1 h3
  have hle : a (m + 2) ≤ q := by
    rw [a_succ_succ]
    exact next_le _ _ _ (terms_prime m _ (a_mem m)).one_lt.le hq hd hqS
  exact lt_of_le_of_ne hle (hnever (m + 2) (by omega))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379775.main := by
  intro h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [Set.mem_Ici] at hn; omega⟩
    exact terms_prime m _ (a_mem m)
  · intro i hi j hj hij
    simp only [Set.mem_Ici] at hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact a_inj hi h hij
    · exact a_inj hj h hij.symm
  · intro q hq
    change q.Prime at hq
    by_contra hnot
    have hnever : ∀ n, 1 ≤ n → a n ≠ q := fun n hn h => hnot ⟨n, hn, h⟩
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact hnever 1 le_rfl (by simp [a, terms])
    have hinf : ∀ N, ∃ n, N ≤ n ∧ 1 ≤ n ∧ q ∣ 2 * a n - 1 := by
      intro N
      induction N with
      | zero =>
        obtain ⟨n, hn, hd⟩ := h1 q hq hq2 hnever
        exact ⟨n, by omega, hn, hd⟩
      | succ N ih =>
        obtain ⟨n, hNn, hn, hd⟩ := ih
        obtain ⟨m, hnm, hm⟩ := h2 q hq hq2 hnever n hn hd
        exact ⟨m, by omega, by omega, hm⟩
    have hH : {n | 1 ≤ n ∧ q ∣ 2 * a n - 1}.Infinite := by
      apply Set.infinite_of_not_bddAbove
      rintro ⟨B, hB⟩
      obtain ⟨n, hn, hn1, hd⟩ := hinf (B + 1)
      have := hB ⟨hn1, hd⟩
      omega
    have hinj : Set.InjOn (fun n => a (n + 1)) {n | 1 ≤ n ∧ q ∣ 2 * a n - 1} := by
      intro i _ j _ hij
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact a_inj (by omega) (by omega : i + 1 < j + 1) hij
      · exact a_inj (by omega) (by omega : j + 1 < i + 1) hij.symm
    have hmaps : Set.MapsTo (fun n => a (n + 1)) {n | 1 ≤ n ∧ q ∣ 2 * a n - 1} (Set.Iio q) :=
      fun n hn => hit_lt q n hq hnever hn.1 hn.2
    exact (Set.infinite_of_injOn_mapsTo hinj hmaps hH) (Set.finite_Iio q)

end OMA.R_oeis_a379775_R1
