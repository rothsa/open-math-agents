import OMAStatements.S_mo_491669

-- Reduction mo-491669.R1 of Is there a Carmichael number $n$ satisfying $\sigma(n)\equiv0 \pmod{n+1}$?
-- Credit: @rothsa
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here (no hypotheses needed): any Carmichael number n with n + 1 ∣ σ(n) is odd and squarefree
-- and satisfies Korselt's criterion (p - 1 ∣ n - 1 for every prime p ∣ n), via Mathlib's Carmichael
-- function λ (λ(n) ∣ n - 1 and λ(p^k) = φ(p^k) for odd p). Writing σ(n) = ∏ (p + 1):
-- * every prime factor is 3 mod 4: otherwise n ≡ 1 (mod 4), so (n + 1)·2^(k-1) ∣ σ(n) with k = ω(n) ≥ 2,
--   while 3^k σ(n) ≤ 4^k n and 2·4^k ≤ 6^k give σ(n) < (n + 1)·2^(k-1);
-- * 3 ∤ n: otherwise every other prime factor is 2 mod 3, so (n + 1)·3^(k-1) ∣ σ(n) = 4·∏_{p ≠ 3} (p + 1),
--   which is too small since 7(p + 1) ≤ 8p for p ≥ 7;
-- * hence every prime factor is at least 7, and σ(n) = t (n + 1) with t ≥ 2 (σ(n) ≥ 1 + p + n);
-- * the number of prime factors is odd (an even number would give n ≡ 1 mod 4);
-- * q mod p ≠ 1 for prime factors p, q (Korselt), and when t = 2 also q mod p ≠ p - 1
--   (p ∣ q + 1 ∣ 2 (n + 1) is impossible for p ∣ n); when t = 2, also 2^(2k-1) ∣ n + 1 since 4 ∣ p + 1.
-- The two hypotheses split the remaining arithmetic core by the quotient t:
-- H1 is the case t = 2 (σ(n) = 2n + 2), H2 is the case t ≥ 3.

namespace OMA.R_mo_491669_R1

open ArithmeticFunction

/-- The core with quotient 2: no composite squarefree n whose prime factors p all satisfy
p ≡ 3 (mod 4), p ≥ 7 and p - 1 ∣ n - 1 has ∏ (p + 1) = 2 (n + 1). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → Squarefree n → Odd n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p % 4 = 3 ∧ 7 ≤ p ∧ (p - 1) ∣ (n - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % p ≠ 1 ∧ q % p ≠ p - 1) →
    2 ^ (2 * n.primeFactors.card - 1) ∣ n + 1 →
    ∏ p ∈ n.primeFactors, (p + 1) ≠ 2 * (n + 1)

/-- The core with quotient at least 3: under the same conditions, ∏ (p + 1) is never t (n + 1)
with t ≥ 3. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → Squarefree n → Odd n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p % 4 = 3 ∧ 7 ≤ p ∧ (p - 1) ∣ (n - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % p ≠ 1) →
    ∀ t : ℕ, 3 ≤ t → ∏ p ∈ n.primeFactors, (p + 1) ≠ t * (n + 1)

lemma carm_dvd {n : ℕ} (hn : 1 < n)
    (hc : ∀ a : ℕ, Nat.Coprime a n → a ^ (n - 1) ≡ 1 [MOD n]) : carmichael n ∣ n - 1 := by
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩
  rw [carmichael_eq_exponent hn0]
  apply Monoid.exponent_dvd_of_forall_pow_eq_one
  intro u
  have hcop : Nat.Coprime (u : ZMod n).val n := ZMod.val_coe_unit_coprime u
  have h := hc _ hcop
  have h2 : (((u : ZMod n).val : ℕ) : ZMod n) ^ (n - 1) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ n).mpr h
    simpa using this
  rw [ZMod.natCast_zmod_val] at h2
  ext
  simpa using h2

lemma odd_of_carm {n : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime)
    (hc : ∀ a : ℕ, Nat.Coprime a n → a ^ (n - 1) ≡ 1 [MOD n]) : Odd n := by
  by_contra hev
  rw [Nat.not_odd_iff_even] at hev
  have hcop : Nat.Coprime (n - 1) n := by
    have : n - 1 + 1 = n := by omega
    have h := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (n - 1))
    rw [this] at h
    exact h
  have h := hc (n - 1) hcop
  have h2 := (ZMod.natCast_eq_natCast_iff _ _ n).mpr h
  have hodd : Odd (n - 1) := by
    obtain ⟨k, hk⟩ := hev; exact ⟨k - 1, by omega⟩
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at h2
  rw [ZMod.natCast_self, zero_sub, hodd.neg_one_pow] at h2
  -- -1 = 1 in ZMod n, so n ∣ 2
  have h3 : ((2 : ℕ) : ZMod n) = 0 := by
    have : (2 : ZMod n) = 1 - (-1) := by ring
    push_cast; rw [this, h2]; ring
  rw [ZMod.natCast_eq_zero_iff] at h3
  have := Nat.le_of_dvd (by norm_num) h3
  interval_cases n
  exact hnp Nat.prime_two

lemma korselt_of_carm {n : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime)
    (hc : ∀ a : ℕ, Nat.Coprime a n → a ^ (n - 1) ≡ 1 [MOD n]) :
    Squarefree n ∧ ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1) := by
  have hcd := carm_dvd hn hc
  have hodd := odd_of_carm hn hnp hc
  have hp2 : ∀ p, p.Prime → p ∣ n → p ≠ 2 := by
    intro p hp hpn h2; subst h2
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpn)
  refine ⟨?_, ?_⟩
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hpn : p ∣ n := Dvd.dvd.trans (Dvd.intro p rfl) hpp
    have h1 : carmichael (p ^ 2) ∣ n - 1 := (carmichael_dvd (by rwa [sq])).trans hcd
    rw [carmichael_pow_of_prime_ne_two 2 hp (hp2 p hp hpn), Nat.totient_prime_pow hp (by norm_num)] at h1
    have h2 : p ∣ n - 1 := (Dvd.intro (p - 1) (by norm_num)).trans h1
    have h3 : p ∣ n - (n - 1) := Nat.dvd_sub hpn h2
    rw [show n - (n - 1) = 1 by omega] at h3
    exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have h1 : carmichael (p ^ 1) ∣ n - 1 := (carmichael_dvd (by rwa [pow_one])).trans hcd
    rw [carmichael_pow_of_prime_ne_two 1 hpp (hp2 p hpp hpn), pow_one, Nat.totient_prime hpp] at h1
    exact h1

lemma sigma_sqf {n : ℕ} (hn : Squarefree n) :
    sigma 1 n = ∏ p ∈ n.primeFactors, (p + 1) := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hn]
  rw [isMultiplicative_sigma.map_prod_of_prime _ (fun p hp => Nat.prime_of_mem_primeFactors hp)]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have := sigma_one_apply_prime_pow (i := 1) (Nat.prime_of_mem_primeFactors hp)
  rw [pow_one] at this
  rw [this]
  simp [Finset.sum_range_succ]
  ring

lemma two_le_card {n : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime) (hsq : Squarefree n) :
    2 ≤ n.primeFactors.card := by
  by_contra h
  push Not at h
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  interval_cases hc : n.primeFactors.card
  · rw [Finset.card_eq_zero] at hc
    rw [hc, Finset.prod_empty] at hprod
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
    rw [hp, Finset.prod_singleton] at hprod
    have : p ∈ n.primeFactors := by rw [hp]; exact Finset.mem_singleton_self p
    exact hnp (hprod ▸ Nat.prime_of_mem_primeFactors this)

lemma prod_bound (S : Finset ℕ) (a b : ℕ) (h : ∀ p ∈ S, a * (p + 1) ≤ b * p) :
    a ^ S.card * ∏ p ∈ S, (p + 1) ≤ b ^ S.card * ∏ p ∈ S, p := by
  have h1 : ∏ p ∈ S, a * (p + 1) ≤ ∏ p ∈ S, b * p := Finset.prod_le_prod' h
  rwa [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const] at h1

lemma pow_dvd_prod (S : Finset ℕ) (q : ℕ) (h : ∀ p ∈ S, q ∣ p + 1) :
    q ^ S.card ∣ ∏ p ∈ S, (p + 1) := by
  have := Finset.prod_dvd_prod_of_dvd (fun _ => q) (fun p => p + 1) h
  rwa [Finset.prod_const] at this

lemma ineq4 (k : ℕ) (hk : 2 ≤ k) : 2 * 4 ^ k ≤ 6 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ, pow_succ]
    have := Nat.mul_le_mul ih (by norm_num : 4 ≤ 6)
    calc 2 * (4 ^ k * 4) = 2 * 4 ^ k * 4 := by ring
      _ ≤ 6 ^ k * 6 := this

lemma ineq3 (t : ℕ) (ht : 1 ≤ t) : 4 * 8 ^ t ≤ 3 * 21 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ, pow_succ]
    have := Nat.mul_le_mul ih (by norm_num : 8 ≤ 21)
    calc 4 * (8 ^ k * 8) = 4 * 8 ^ k * 8 := by ring
      _ ≤ 3 * 21 ^ k * 21 := this
      _ = 3 * (21 ^ k * 21) := by ring

/-- A witness cannot be 1 mod 4. -/
lemma not_one_mod4 {n : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime) (hsq : Squarefree n) (hodd : Odd n)
    (hd : (n + 1) ∣ ∏ p ∈ n.primeFactors, (p + 1)) (hn1 : n % 4 = 1) : False := by
  set S := n.primeFactors with hS
  have hprod : ∏ p ∈ S, p = n := Nat.prod_primeFactors_of_squarefree hsq
  have hoddp : ∀ p ∈ S, Odd p := fun p hp =>
    Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hp)
  set k := S.card
  have hk2 : 2 ≤ k := two_le_card hn hnp hsq
  have h2k : 2 ^ k ∣ ∏ p ∈ S, (p + 1) := pow_dvd_prod S 2 (fun p hp => by
    obtain ⟨j, hj⟩ := hoddp p hp; exact ⟨j + 1, by omega⟩)
  set m := (n + 1) / 2 with hm
  have hm2 : n + 1 = 2 * m := by omega
  have hmodd : Odd m := ⟨(n + 1) / 4, by omega⟩
  have hcop : Nat.Coprime m (2 ^ k) := Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hmodd)
  have hmd : m ∣ ∏ p ∈ S, (p + 1) := (Dvd.intro_left 2 hm2.symm).trans hd
  have hmul := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hmd h2k
  have hpos : 0 < ∏ p ∈ S, (p + 1) := Finset.prod_pos (fun p _ => by omega)
  have hle := Nat.le_of_dvd hpos hmul
  have hb := prod_bound S 3 4 (fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have := hoddp p hp
    obtain ⟨j, hj⟩ := this; omega)
  rw [hprod] at hb
  have h6 := ineq4 k hk2
  have e6 : (6 : ℕ) ^ k = 3 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  -- 3^k * m * 2^k ≤ 3^k * σ ≤ 4^k * n
  have hA : 3 ^ k * (m * 2 ^ k) ≤ 4 ^ k * n :=
    le_trans (Nat.mul_le_mul_left _ hle) hb
  have hB : 6 ^ k * (n + 1) ≤ 2 * 4 ^ k * n := by
    rw [e6, hm2]; nlinarith [hA]
  have hpos6 : 0 < 6 ^ k := by positivity
  nlinarith [hB, h6]

/-- Every prime factor is 3 mod 4. -/
lemma mod4 {n : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime) (hsq : Squarefree n) (hodd : Odd n)
    (hk : ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1))
    (hd : (n + 1) ∣ ∏ p ∈ n.primeFactors, (p + 1)) :
    ∀ p ∈ n.primeFactors, p % 4 = 3 := by
  intro p0 hp0
  by_contra hne
  have hoddp : Odd p0 := Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hp0)
  have hp01 : p0 % 4 = 1 := by
    obtain ⟨j, hj⟩ := hoddp; omega
  have h4 : 4 ∣ n - 1 := (Nat.dvd_of_mod_eq_zero (by omega : (p0 - 1) % 4 = 0)).trans (hk p0 hp0)
  exact not_one_mod4 hn hnp hsq hodd hd (by omega)

/-- A product of numbers that are 3 mod 4 is 1 mod 4 exactly when there is an even number of them. -/
lemma prod_mod4 (S : Finset ℕ) (h : ∀ p ∈ S, p % 4 = 3) :
    (∏ p ∈ S, p) % 4 = if Even S.card then 1 else 3 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.mul_mod,
      h a (Finset.mem_insert_self a s), ih (fun p hp => h p (Finset.mem_insert_of_mem hp))]
    by_cases he : Even s.card
    · have : ¬ Even (s.card + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
      simp [he, this]
    · have : Even (s.card + 1) := by rw [Nat.even_add_one]; exact he
      simp [he, this]

/-- The number of prime factors is odd. -/
lemma card_odd {n : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime) (hsq : Squarefree n) (hodd : Odd n)
    (h4 : ∀ p ∈ n.primeFactors, p % 4 = 3)
    (hd : (n + 1) ∣ ∏ p ∈ n.primeFactors, (p + 1)) : Odd n.primeFactors.card := by
  by_contra he
  rw [Nat.not_odd_iff_even] at he
  have hm := prod_mod4 n.primeFactors h4
  rw [Nat.prod_primeFactors_of_squarefree hsq, if_pos he] at hm
  exact not_one_mod4 hn hnp hsq hodd hd hm

/-- Korselt forbids q ≡ 1 (mod p) for prime factors p, q. -/
lemma not_one_mod {n : ℕ} (hn : 1 < n) (hk : ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1))
    {p q : ℕ} (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) : q % p ≠ 1 := by
  intro h1
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hdq : p ∣ q - 1 := by
    apply Nat.dvd_of_mod_eq_zero
    apply Nat.sub_mod_eq_zero_of_mod_eq
    rw [h1, Nat.mod_eq_of_lt hpp.one_lt]
  have hpn1 : p ∣ n - 1 := hdq.trans (hk q hq)
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have : p ∣ n - (n - 1) := Nat.dvd_sub hpn hpn1
  rw [show n - (n - 1) = 1 by omega] at this
  exact hpp.one_lt.ne' (Nat.dvd_one.mp this)

/-- If σ(n) = 2(n + 1) and n is odd, then q ≢ -1 (mod p) for prime factors p, q. -/
lemma not_neg_one_mod {n : ℕ} (hodd : Odd n)
    (h2 : ∏ p ∈ n.primeFactors, (p + 1) = 2 * (n + 1))
    {p q : ℕ} (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) : q % p ≠ p - 1 := by
  intro h1
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hpodd : Odd p := Odd.of_dvd_nat hodd hpn
  have hdq : p ∣ q + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, h1, Nat.mod_eq_of_lt hpp.one_lt]
    have := hpp.one_lt
    rw [show p - 1 + 1 = p by omega, Nat.mod_self]
  have hd2 : p ∣ 2 * (n + 1) := h2 ▸ hdq.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hq)
  have hcop : Nat.Coprime p 2 := (Nat.coprime_two_right).mpr hpodd
  have hd1 : p ∣ n + 1 := hcop.dvd_of_dvd_mul_left hd2
  have : p ∣ n + 1 - n := Nat.dvd_sub hd1 hpn
  rw [show n + 1 - n = 1 by omega] at this
  exact hpp.one_lt.ne' (Nat.dvd_one.mp this)

/-- 3 does not divide n. -/
lemma not3 {n : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (hk : ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1))
    (h4 : ∀ p ∈ n.primeFactors, p % 4 = 3)
    (hd : (n + 1) ∣ ∏ p ∈ n.primeFactors, (p + 1)) :
    3 ∉ n.primeFactors := by
  intro h3
  set S := n.primeFactors with hS
  have hprod : ∏ p ∈ S, p = n := Nat.prod_primeFactors_of_squarefree hsq
  have h3n : 3 ∣ n := Nat.dvd_of_mem_primeFactors h3
  set T := S.erase 3 with hT
  have hTS : ∀ p ∈ T, p ∈ S := fun p hp => Finset.mem_of_mem_erase hp
  have hT3 : ∀ p ∈ T, p ≠ 3 := fun p hp => Finset.ne_of_mem_erase hp
  have h7 : ∀ p ∈ T, 7 ≤ p := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors (hTS p hp)
    have := h4 p (hTS p hp)
    have := hT3 p hp
    have := hpr.two_le
    by_contra hlt
    interval_cases p <;> omega
  have hdiv3 : ∀ p ∈ T, 3 ∣ p + 1 := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors (hTS p hp)
    have hne1 : p % 3 ≠ 1 := by
      intro h1
      have h3d : 3 ∣ n - 1 := (Nat.dvd_of_mod_eq_zero (by have := h7 p hp; omega)).trans (hk p (hTS p hp))
      have : 3 ∣ n - (n - 1) := Nat.dvd_sub h3n h3d
      rw [show n - (n - 1) = 1 by omega] at this
      omega
    have hne0 : p % 3 ≠ 0 := by
      intro h0
      have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp this
      exact hT3 p hp this.symm
    omega
  have hsig : ∏ p ∈ S, (p + 1) = 4 * ∏ p ∈ T, (p + 1) := by
    rw [hT, Finset.mul_prod_erase S (fun p => p + 1) h3]
  have hnT : 3 * ∏ p ∈ T, p = n := by
    rw [hT, Finset.mul_prod_erase S (fun p => p) h3, hprod]
  set t := T.card
  have ht : t + 1 = S.card := Finset.card_erase_add_one h3
  have ht1 : 1 ≤ t := by
    have h2 : 2 ≤ S.card := two_le_card hn hnp hsq
    omega
  have h3t : 3 ^ t ∣ ∏ p ∈ S, (p + 1) := by
    rw [hsig]; exact Dvd.dvd.mul_left (pow_dvd_prod T 3 hdiv3) 4
  have hcop : Nat.Coprime (n + 1) (3 ^ t) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h
    have h' : 3 ∣ (n + 1) - n := Nat.dvd_sub h h3n
    rw [show n + 1 - n = 1 by omega] at h'
    norm_num at h'
  have hmul := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hd h3t
  have hpos : 0 < ∏ p ∈ S, (p + 1) := Finset.prod_pos (fun p _ => by omega)
  have hle := Nat.le_of_dvd hpos hmul
  rw [hsig] at hle
  have hb := prod_bound T 7 8 (fun p hp => by have := h7 p hp; omega)
  have hi := ineq3 t ht1
  have e21 : (21 : ℕ) ^ t = 7 ^ t * 3 ^ t := by rw [← mul_pow]; norm_num
  -- (n+1) 3^t 7^t ≤ 4 * 7^t ∏(p+1) ≤ 4 * 8^t ∏ p ; times 3
  have hA : 7 ^ t * ((n + 1) * 3 ^ t) ≤ 7 ^ t * (4 * ∏ p ∈ T, (p + 1)) := Nat.mul_le_mul_left _ hle
  have hB : 3 * 21 ^ t * (n + 1) ≤ 4 * 8 ^ t * n := by
    rw [e21]
    calc 3 * (7 ^ t * 3 ^ t) * (n + 1) = 3 * 7 ^ t * ((n + 1) * 3 ^ t) := by ring
      _ ≤ 3 * 7 ^ t * (4 * ∏ p ∈ T, (p + 1)) := Nat.mul_le_mul_left _ hle
      _ = 12 * (7 ^ t * ∏ p ∈ T, (p + 1)) := by ring
      _ ≤ 12 * (8 ^ t * ∏ p ∈ T, p) := Nat.mul_le_mul_left _ hb
      _ = 4 * 8 ^ t * n := by rw [← hnT]; ring
  have hpos21 : 0 < 21 ^ t := by positivity
  nlinarith [hB, hi]

/-- If σ(n) = 2(n + 1) and every prime factor is 3 mod 4, then 2^(2k-1) ∣ n + 1 (k = ω(n) ≥ 1). -/
lemma two_adic {n : ℕ} (h4 : ∀ p ∈ n.primeFactors, p % 4 = 3)
    (h2 : ∏ p ∈ n.primeFactors, (p + 1) = 2 * (n + 1)) (hk : 1 ≤ n.primeFactors.card) :
    2 ^ (2 * n.primeFactors.card - 1) ∣ n + 1 := by
  have h4k : 4 ^ n.primeFactors.card ∣ 2 * (n + 1) :=
    h2 ▸ pow_dvd_prod _ 4 (fun p hp => by have := h4 p hp; omega)
  have e : (4 : ℕ) ^ n.primeFactors.card = 2 * 2 ^ (2 * n.primeFactors.card - 1) := by
    rw [← pow_succ', show 2 * n.primeFactors.card - 1 + 1 = 2 * n.primeFactors.card by omega,
      pow_mul]
    norm_num
  rw [e] at h4k
  exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h4k

/-- σ(n) > n + 1 for composite n. -/
lemma sigma_gt {n : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime) : n + 1 < sigma 1 n := by
  have hmf : n.minFac ∣ n := Nat.minFac_dvd n
  have hmf1 : 1 < n.minFac := (Nat.minFac_prime (by omega)).one_lt
  have hmfn : n.minFac ≠ n := fun h => hnp (h ▸ Nat.minFac_prime (by omega))
  have hmfle : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) hmfn
  rw [sigma_one_apply]
  have hsub : ({1, n.minFac, n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl
    · exact ⟨one_dvd _, by omega⟩
    · exact ⟨hmf, by omega⟩
    · exact ⟨dvd_refl _, by omega⟩
  have := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_singleton] at this
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_491669.main := by
  intro h1 h2 ⟨n, hn, hnp, hc, hd⟩
  have hodd := odd_of_carm hn hnp hc
  obtain ⟨hsq, hk⟩ := korselt_of_carm hn hnp hc
  have hsig := sigma_sqf hsq
  rw [hsig] at hd
  have h4 := mod4 hn hnp hsq hodd hk hd
  have h3 := not3 hn hnp hsq hk h4 hd
  have hcond : ∀ p ∈ n.primeFactors, p % 4 = 3 ∧ 7 ≤ p ∧ (p - 1) ∣ (n - 1) := by
    intro p hp
    refine ⟨h4 p hp, ?_, hk p hp⟩
    have hpr := Nat.prime_of_mem_primeFactors hp
    have h43 := h4 p hp
    have hne : p ≠ 3 := fun h => h3 (h ▸ hp)
    have := hpr.two_le
    by_contra hlt
    interval_cases p <;> omega
  have hco := card_odd hn hnp hsq hodd h4 hd
  have hn1 : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % p ≠ 1 :=
    fun p hp q hq => not_one_mod hn hk hp hq
  obtain ⟨t, ht⟩ := hd
  have hgt := sigma_gt hn hnp
  rw [hsig, ht] at hgt
  have ht2 : 2 ≤ t := by
    by_contra hlt
    interval_cases t <;> omega
  rcases Nat.lt_or_ge t 3 with hlt | hge
  · have : t = 2 := by omega
    subst this
    have h2e : ∏ p ∈ n.primeFactors, (p + 1) = 2 * (n + 1) := by rw [ht]; ring
    exact h1 n hn hnp hsq hco hcond
      (fun p hp q hq => ⟨hn1 p hp q hq, not_neg_one_mod hodd h2e hp hq⟩)
      (two_adic h4 h2e (by obtain ⟨j, hj⟩ := hco; omega)) h2e
  · exact h2 n hn hnp hsq hco hcond hn1 t hge (by rw [ht]; ring)

end OMA.R_mo_491669_R1
