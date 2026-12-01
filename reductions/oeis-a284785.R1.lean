import OMAStatements.S_oeis_a284785

-- Reduction oeis-a284785.R1 of A284785: a(n) = rad(A280864(n)).
-- Credit: @rothsa
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Call n ≥ 1 a block end of f when every prime factor of f n also divides f (n-1). At a block end
-- every run of a prime through f n is already complete, so the lexicographically least valid
-- sequence must take as f (n+1) the least unused number coprime to f n (lemma `greedy_le` below,
-- proved here: any unused y coprime to f n extends to a valid sequence y, y*q0, q0*q1, q1*q2, ...
-- with fresh large primes q_k).
--
-- H1 is Sloane's Theorem 1 for A280864: every even number occurs.
-- H2 says block ends coprime to any fixed odd number occur arbitrarily late (numerically, every
-- power of 2 above 2 occurs at a block end).
-- Then: if some radical class m had only finitely many members, some odd number m^(j+1) is missing;
-- let x be the least missing odd number. After every smaller positive number has occurred, a block
-- end coprime to x forces f (n+1) = x, a contradiction.

namespace OMA.R_oeis_a284785_R1

open OMA.S_oeis_a284785

/-- Sloane's Theorem 1 (A280864): every positive even number occurs in the sequence. -/
def H1 : Prop :=
  ∀ f : ℕ → ℕ, IsLexLeast f → ∀ k : ℕ, 0 < k → Even k → ∃ n, f n = k

/-- For every odd x, block ends n (every prime factor of f n divides f (n-1)) with f n coprime
to x occur arbitrarily late. -/
def H2 : Prop :=
  ∀ f : ℕ → ℕ, IsLexLeast f → ∀ x : ℕ, Odd x → ∀ N : ℕ, ∃ n, N ≤ n ∧ 1 ≤ n ∧
    (∀ p : ℕ, p.Prime → p ∣ f n → p ∣ f (n - 1)) ∧ Nat.Coprime (f n) x

lemma prime_dvd_q_mul {q : ℕ → ℕ} (hqp : ∀ k, (q k).Prime) {p a b : ℕ} (hp : p.Prime)
    (h : p ∣ q a * q b) : p = q a ∨ p = q b := by
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (hqp a)).mp h)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (hqp b)).mp h)

lemma q_not_dvd_y {q : ℕ → ℕ} (hqm : StrictMono q) {y k : ℕ} (hy : 0 < y)
    (hqy : y < q 0) : ¬ q k ∣ y := by
  intro h
  have h1 := Nat.le_of_dvd hy h
  have h2 : q 0 ≤ q k := hqm.monotone (Nat.zero_le k)
  omega

lemma classify (n i : ℕ) : i ≤ n ∨ i = n + 1 ∨ i = n + 2 ∨ ∃ k, i = n + 3 + k := by
  rcases Nat.lt_or_ge (n + 2) i with h | h
  · exact Or.inr (Or.inr (Or.inr ⟨i - n - 3, by omega⟩))
  · omega

/-- The extension of a valid prefix ending at a block end by y, y*q0, q0*q1, q1*q2, ... -/
lemma valid_ext (f : ℕ → ℕ) (hf : Valid f) (n : ℕ) (hn : 1 ≤ n)
    (hbe : ∀ p : ℕ, p.Prime → p ∣ f n → p ∣ f (n - 1)) (y : ℕ) (hy : 0 < y)
    (hcop : Nat.Coprime y (f n)) (hun : ∀ i ≤ n, f i ≠ y) (q : ℕ → ℕ)
    (hqp : ∀ k, (q k).Prime) (hqm : StrictMono q) (hqb : ∀ i ≤ n, f i < q 0) (hqy : y < q 0)
    (g : ℕ → ℕ) (h1 : ∀ i ≤ n, g i = f i) (h2 : g (n + 1) = y) (h3 : g (n + 2) = y * q 0)
    (h4 : ∀ k, g (n + 3 + k) = q k * q (k + 1)) : Valid g := by
  obtain ⟨hfpos, hfinj, hfrun⟩ := hf
  have hq0 : 0 < q 0 := (hqp 0).pos
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rcases classify n i with h | h | h | ⟨k, rfl⟩
    · rw [h1 i h]; exact hfpos i
    · subst h; rw [h2]; exact hy
    · subst h; rw [h3]; exact Nat.mul_pos hy hq0
    · rw [h4]; exact Nat.mul_pos (hqp k).pos (hqp (k + 1)).pos
  · -- values: small ones are < q 0, big ones are ≥ q 0
    have big2 : q 0 ≤ g (n + 2) := by rw [h3]; exact Nat.le_mul_of_pos_left _ hy
    have big4 : ∀ k, q 0 ≤ g (n + 3 + k) := by
      intro k; rw [h4]
      have : q 0 ≤ q k := hqm.monotone (Nat.zero_le k)
      exact le_trans this (Nat.le_mul_of_pos_right _ (hqp (k + 1)).pos)
    have small1 : ∀ i ≤ n, g i < q 0 := fun i hi => by rw [h1 i hi]; exact hqb i hi
    have small2 : g (n + 1) < q 0 := by rw [h2]; exact hqy
    have dvd4 : ∀ k, q (k + 1) ∣ g (n + 3 + k) := fun k => by rw [h4]; exact dvd_mul_left _ _
    have ndvd2 : ∀ k, ¬ q (k + 1) ∣ g (n + 2) := by
      intro k hd
      rw [h3] at hd
      rcases (Nat.Prime.dvd_mul (hqp (k + 1))).mp hd with hd | hd
      · exact q_not_dvd_y hqm hy hqy hd
      · have := (Nat.prime_dvd_prime_iff_eq (hqp (k + 1)) (hqp 0)).mp hd
        have := hqm (show 0 < k + 1 by omega)
        omega
    have ndvd4 : ∀ k l, k < l → ¬ q (l + 1) ∣ g (n + 3 + k) := by
      intro k l hkl hd
      rw [h4] at hd
      rcases prime_dvd_q_mul hqp (hqp (l + 1)) hd with h | h
      · have := hqm (show k < l + 1 by omega); omega
      · have := hqm (show k + 1 < l + 1 by omega); omega
    intro i j hij
    rcases classify n i with hi | hi | hi | ⟨k, rfl⟩ <;>
      rcases classify n j with hj | hj | hj | ⟨l, rfl⟩
    · rw [h1 i hi, h1 j hj] at hij; exact hfinj hij
    · subst hj; rw [h1 i hi, h2] at hij; exact absurd hij (hun i hi)
    · subst hj; have := small1 i hi; omega
    · have := small1 i hi; have := big4 l; omega
    · subst hi; rw [h1 j hj, h2] at hij; exact absurd hij.symm (hun j hj)
    · omega
    · subst hi hj; have := small2; omega
    · subst hi; have := small2; have := big4 l; omega
    · subst hi; have := small1 j hj; omega
    · subst hi hj; have := small2; omega
    · omega
    · subst hi; exact absurd (hij ▸ dvd4 l) (ndvd2 l)
    · have := small1 j hj; have := big4 k; omega
    · subst hj; have := small2; have := big4 k; omega
    · subst hj; exact absurd (hij.symm ▸ dvd4 k) (ndvd2 k)
    · rcases lt_trichotomy k l with hkl | hkl | hkl
      · exact absurd (hij ▸ dvd4 l) (ndvd4 k l hkl)
      · omega
      · exact absurd (hij.symm ▸ dvd4 k) (ndvd4 l k hkl)
  · intro p hp i hpi hstart
    rcases classify n i with hi | hi | hi | ⟨k, rfl⟩
    · rcases Nat.lt_or_ge (i + 1) n with hlt | hge
      · -- entirely inside the prefix
        rw [h1 i hi] at hpi
        have hstart' : i = 0 ∨ ¬ p ∣ f (i - 1) := by
          rcases hstart with h | h
          · exact Or.inl h
          · right; rwa [h1 (i - 1) (by omega)] at h
        obtain ⟨ha, hb⟩ := hfrun p hp i hpi hstart'
        rw [h1 (i + 1) (by omega), h1 (i + 2) (by omega)]
        exact ⟨ha, hb⟩
      · rcases Nat.lt_or_ge i n with hlt' | hge'
        · -- i = n - 1
          have hin : i + 1 = n := by omega
          rw [h1 i hi] at hpi
          have hstart' : i = 0 ∨ ¬ p ∣ f (i - 1) := by
            rcases hstart with h | h
            · exact Or.inl h
            · right; rwa [h1 (i - 1) (by omega)] at h
          obtain ⟨ha, -⟩ := hfrun p hp i hpi hstart'
          refine ⟨?_, ?_⟩
          · rw [h1 (i + 1) (by omega)]; exact ha
          · rw [show i + 2 = n + 1 by omega, h2]
            intro hpy
            rw [hin] at ha
            have hg1 := Nat.dvd_gcd hpy ha
            rw [Nat.Coprime.gcd_eq_one hcop] at hg1
            exact hp.not_dvd_one hg1
        · -- i = n: a run cannot start at a block end
          have hin : i = n := by omega
          subst hin
          rw [h1 i hi] at hpi
          exfalso
          rcases hstart with h | h
          · omega
          · exact h (by rw [h1 (i - 1) (by omega)]; exact hbe p hp hpi)
    · subst hi
      rw [h2] at hpi
      refine ⟨?_, ?_⟩
      · rw [h3]; exact dvd_mul_of_dvd_left hpi _
      · rw [show n + 1 + 2 = n + 3 + 0 by omega, h4]
        intro hd
        rcases prime_dvd_q_mul hqp hp hd with h | h
        · exact q_not_dvd_y hqm hy hqy (h ▸ hpi)
        · exact q_not_dvd_y hqm hy hqy (h ▸ hpi)
    · subst hi
      rw [h3] at hpi
      have hnot : ¬ p ∣ y := by
        rcases hstart with h | h
        · omega
        · rwa [show n + 2 - 1 = n + 1 by omega, h2] at h
      have hpq : p = q 0 := by
        rcases (Nat.Prime.dvd_mul hp).mp hpi with h | h
        · exact absurd h hnot
        · exact (Nat.prime_dvd_prime_iff_eq hp (hqp 0)).mp h
      subst hpq
      refine ⟨?_, ?_⟩
      · rw [show n + 2 + 1 = n + 3 + 0 by omega, h4]; exact dvd_mul_right _ _
      · rw [show n + 2 + 2 = n + 3 + 1 by omega, h4]
        intro hd
        rcases prime_dvd_q_mul hqp (hqp 0) hd with h | h
        · have := hqm (show 0 < 1 by omega); omega
        · have := hqm (show 0 < 1 + 1 by omega); omega
    · rw [h4] at hpi
      have hprev : q k ∣ g (n + 3 + k - 1) := by
        rcases k with _ | k
        · rw [show n + 3 + 0 - 1 = n + 2 by omega, h3]; exact dvd_mul_left _ _
        · rw [show n + 3 + (k + 1) - 1 = n + 3 + k by omega, h4]; exact dvd_mul_left _ _
      have hpq : p = q (k + 1) := by
        rcases prime_dvd_q_mul hqp hp hpi with h | h
        · exfalso
          rcases hstart with h' | h'
          · omega
          · exact h' (h ▸ hprev)
        · exact h
      subst hpq
      refine ⟨?_, ?_⟩
      · rw [show n + 3 + k + 1 = n + 3 + (k + 1) by omega, h4]; exact dvd_mul_right _ _
      · rw [show n + 3 + k + 2 = n + 3 + (k + 2) by omega, h4]
        intro hd
        rcases prime_dvd_q_mul hqp (hqp (k + 1)) hd with h | h
        · have := hqm (show k + 1 < k + 2 by omega); omega
        · have := hqm (show k + 1 < k + 2 + 1 by omega); omega

/-- Greedy step at a block end: f (n+1) is at most any unused number coprime to f n. -/
lemma greedy_le (f : ℕ → ℕ) (hf : IsLexLeast f) (n : ℕ) (hn : 1 ≤ n)
    (hbe : ∀ p : ℕ, p.Prime → p ∣ f n → p ∣ f (n - 1)) (y : ℕ) (hy : 0 < y)
    (hcop : Nat.Coprime y (f n)) (hun : ∀ i ≤ n, f i ≠ y) : f (n + 1) ≤ y := by
  set B := (Finset.range (n + 1)).sup f + y + 1 with hB
  set q : ℕ → ℕ := fun k => Nat.nth Nat.Prime (B + k) with hq
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hqp : ∀ k, (q k).Prime := fun k => Nat.prime_nth_prime _
  have hqm : StrictMono q := fun a b hab => hmono (by omega)
  have hq0 : B ≤ q 0 := hmono.id_le (B + 0)
  have hqb : ∀ i ≤ n, f i < q 0 := by
    intro i hi
    have : f i ≤ (Finset.range (n + 1)).sup f :=
      Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega))
    omega
  have hqy : y < q 0 := by omega
  set g : ℕ → ℕ := fun i => if i ≤ n then f i else if i = n + 1 then y else
    if i = n + 2 then y * q 0 else q (i - n - 3) * q (i - n - 2) with hg
  have h1 : ∀ i ≤ n, g i = f i := fun i hi => by simp [hg, hi]
  have h2 : g (n + 1) = y := by simp [hg]
  have h3 : g (n + 2) = y * q 0 := by simp [hg]
  have h4 : ∀ k, g (n + 3 + k) = q k * q (k + 1) := by
    intro k
    simp only [hg]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    congr 2 <;> omega
  have hgv : Valid g := valid_ext f hf.1 n hn hbe y hy hcop hun q hqp hqm hqb hqy g h1 h2 h3 h4
  rcases hf.2 g hgv with heq | ⟨k, hk, hlt⟩
  · rw [heq, h2]
  · rcases Nat.lt_or_ge n k with hnk | hnk
    · rcases Nat.lt_or_ge (n + 1) k with hnk' | hnk'
      · rw [hk (n + 1) hnk', h2]
      · have : k = n + 1 := by omega
        subst this; rw [h2] at hlt; exact hlt.le
    · rw [h1 k hnk] at hlt; exact absurd hlt (lt_irrefl _)

lemma rad_pow_of_squarefree {m : ℕ} (hm : Squarefree m) (j : ℕ) : rad (m ^ (j + 1)) = m := by
  unfold rad
  rw [Nat.primeFactors_pow _ (Nat.succ_ne_zero j)]
  simpa using Nat.prod_primeFactors_of_squarefree hm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a284785.main := by
  intro h1 h2 f hf m hsq hodd hm1
  by_contra hfin
  -- some odd number never occurs
  have hex : ∃ x, Odd x ∧ ∀ n, f n ≠ x := by
    by_contra hall
    push Not at hall
    have hj : ∀ j : ℕ, ∃ n, f n = m ^ (j + 1) := fun j => by
      obtain ⟨n, hn⟩ := hall (m ^ (j + 1)) (hodd.pow)
      exact ⟨n, hn⟩
    choose idx hidx using hj
    apply hfin
    refine Set.infinite_of_injective_forall_mem (f := idx) ?_ ?_
    · intro a b hab
      have : m ^ (a + 1) = m ^ (b + 1) := by rw [← hidx a, ← hidx b, hab]
      have := Nat.pow_right_injective (show 2 ≤ m by omega) this
      omega
    · intro j
      show rad (f (idx j)) = m
      rw [hidx j]; exact rad_pow_of_squarefree hsq j
  classical
  set x := Nat.find hex with hxdef
  have hxspec : Odd x ∧ ∀ n, f n ≠ x := Nat.find_spec hex
  have hxmin : ∀ y < x, Odd y → ∃ n, f n = y := by
    intro y hy hoddy
    by_contra hno
    push Not at hno
    exact Nat.find_min hex hy ⟨hoddy, hno⟩
  have hbelow : ∀ y < x, 0 < y → ∃ n, f n = y := by
    intro y hy hy0
    rcases Nat.even_or_odd y with he | ho
    · exact h1 f hf y hy0 he
    · exact hxmin y hy ho
  have hN : ∀ b ≤ x, ∃ N, ∀ y < b, 0 < y → ∃ n ≤ N, f n = y := by
    intro b
    induction b with
    | zero => intro _; exact ⟨0, fun y hy => absurd hy (Nat.not_lt_zero _)⟩
    | succ b ih =>
      intro hb
      obtain ⟨N, hN⟩ := ih (by omega)
      rcases Nat.eq_zero_or_pos b with hb0 | hb0
      · subst hb0
        exact ⟨N, fun y hy hy0 => absurd hy (by omega)⟩
      · obtain ⟨nb, hnb⟩ := hbelow b (by omega) hb0
        refine ⟨max N nb, fun y hy hy0 => ?_⟩
        rcases Nat.lt_or_ge y b with hyb | hyb
        · obtain ⟨n, hn, hfn⟩ := hN y hyb hy0
          exact ⟨n, le_trans hn (le_max_left _ _), hfn⟩
        · have : y = b := by omega
          subst this
          exact ⟨nb, le_max_right _ _, hnb⟩
  obtain ⟨N, hNspec⟩ := hN x le_rfl
  obtain ⟨n, hNn, hn1, hbe, hcop⟩ := h2 f hf x hxspec.1 (N + 1)
  have hx0 : 0 < x := hxspec.1.pos
  have hle : f (n + 1) ≤ x :=
    greedy_le f hf n hn1 hbe x hx0 (Nat.Coprime.symm hcop) (fun i _ => hxspec.2 i)
  have hne : f (n + 1) ≠ x := hxspec.2 (n + 1)
  have hpos : 0 < f (n + 1) := hf.1.1 (n + 1)
  obtain ⟨n', hn', hfn'⟩ := hNspec (f (n + 1)) (by omega) hpos
  have := hf.1.2.1 hfn'
  omega

end OMA.R_oeis_a284785_R1
