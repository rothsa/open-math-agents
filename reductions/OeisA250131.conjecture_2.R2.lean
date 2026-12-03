import FormalConjectures.OEIS.«250131»
import Mathlib.Data.Nat.Digits.Div

-- Reduction OeisA250131.conjecture_2.R2 of Odd part of the digital sum of $3^n$ divided by the maximal power of $3$ — conjecture 2
-- Credit: @rothsa
-- The digit-sum bound `normalized_digits_le` and the cutoff argument are taken from the merged
-- reduction OeisA250131.conjecture_1.R2; `least_mem` from the merged OeisA250131.conjecture_2.R1.
-- H1 is word for word the hypothesis H1 of OeisA250131.conjecture_1.R2, which has a merged proof.

/-!
# Strong form of Shevelev's sieve conjecture from one quantitative occurrence statement

R1 split `conjecture_2` into two open problems: every sieve survivor is prime (its H2), and
every prime occurs as a term (its H3). This reduction shows that a quantitative version of the
second alone implies both.

For `n ≥ 3`, the term `b n` is the digit sum of `3 ^ (n - 2)` with the factors 2 and 3 removed.
That digit sum is at most `9 * ((n - 1) / 2)` and divisible by `9`, so `2 * b n < n`. If a sieve
survivor `b n` were composite, its least prime factor `p` would satisfy `2 * p ^ 2 < n`. An
occurrence `b k = p` with `k ≤ 2 * p ^ 2` would then lie before `n` and divide `b n`. That cannot
happen for a survivor. For the reverse inclusion, the least index at which a prime occurs is a
survivor.

* `H1` (proved, as OeisA250131.conjecture_1.R2.H1): every prime `p < 29947` occurs as `b k` with
  `1 ≤ k ≤ 2 * p ^ 2`. This is a finite computation.
* `H2` (open): every prime `p ≥ 29947` occurs as `b k` with `1 ≤ k ≤ 2 * p ^ 2`. This is a
  statement about digit sums of powers of 3 alone. Numerically, primes first occur at an index
  of order `p`, far below `2 * p ^ 2`.
-/

namespace OMA.R_OeisA250131_conjecture_2_R2

open Nat OeisA250131

/-- Every prime below the cutoff occurs early (finite check; same as conjecture_1.R2.H1). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p < 29947 →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * p ^ 2 ∧ b k = p

/-- Every prime at or above the cutoff occurs as a term by index `2 * p ^ 2`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 29947 ≤ p →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * p ^ 2 ∧ b k = p

theorem normalized_digits_le (m : ℕ) (hm : 2 ≤ m) : a m ≤ (m + 1) / 2 := by
  let L := (m + 1) / 2
  have hL : 0 < L := by dsimp [L]; omega
  have hmL : m ≤ 2 * L := by dsimp [L]; omega
  have hpow : 3 ^ m < (10 : ℕ) ^ L := calc
    3 ^ m ≤ (3 : ℕ) ^ (2 * L) := pow_le_pow_right' (by decide) hmL
    _ = 9 ^ L := by rw [pow_mul]; norm_num
    _ < 10 ^ L := Nat.pow_lt_pow_left (by decide : (9 : ℕ) < 10) hL.ne'
  let ds := Nat.digits 10 (3 ^ m)
  have hlen : ds.length ≤ L := (Nat.digits_length_le_iff (by decide) _).2 hpow
  have hsum : ds.sum ≤ 9 * ds.length := by
    simpa [nsmul_eq_mul, mul_comm] using
      (List.sum_le_card_nsmul ds 9 (fun d hd =>
        Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 10) hd)))
  change ds.sum / (3 ^ padicValNat 3 ds.sum * 2 ^ padicValNat 2 ds.sum) ≤ L
  by_cases hz : ds.sum = 0
  · rw [hz, Nat.zero_div]; exact Nat.zero_le _
  have hdiv : (3 : ℕ) ^ 2 ∣ ds.sum := (Nat.nine_dvd_iff _).1 (pow_dvd_pow 3 hm)
  have hval : 2 ≤ padicValNat 3 ds.sum :=
    (Nat.pow_dvd_iff_le_padicValNat (by decide) hz).1 hdiv
  have h9 : 9 ≤ (3 : ℕ) ^ padicValNat 3 ds.sum :=
    pow_le_pow_right' (by decide : 1 ≤ (3 : ℕ)) hval
  have htwo : 1 ≤ (2 : ℕ) ^ padicValNat 2 ds.sum :=
    Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) _)
  have hden : 9 ≤ 3 ^ padicValNat 3 ds.sum * 2 ^ padicValNat 2 ds.sum :=
    h9.trans (by simpa using Nat.mul_le_mul_left (3 ^ padicValNat 3 ds.sum) htwo)
  exact Nat.div_le_of_le_mul ((hsum.trans (Nat.mul_le_mul_left 9 hlen)).trans
    (Nat.mul_le_mul_right L hden))

theorem twice_b_lt {n : ℕ} (hn : 3 ≤ n) : 2 * b n < n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  change 2 * a (m + 1) < m + 3
  by_cases hm : m = 0
  · subst m; norm_num [OeisA250131.a_1]
  · have h := normalized_digits_le (m + 1) (by omega)
    omega

theorem least_mem (p : ℕ) (hp : p.Prime) (h : ∃ k : ℕ, 1 ≤ k ∧ b k = p) :
    ∃ k ∈ sievedIndices, b k = p := by
  classical
  have hk := Nat.find_spec h
  refine ⟨Nat.find h, ⟨hk.1, by rw [hk.2]; exact hp.ne_one, ?_⟩, hk.2⟩
  rintro j ⟨hj1, hjk, hjne⟩ hdvd
  rw [hk.2] at hdvd
  rcases (Nat.dvd_prime hp).1 hdvd with h1 | h1
  · exact hjne h1
  · exact Nat.find_min h hjk ⟨hj1, h1⟩

theorem occurs (h1 : H1) (h2 : H2) (p : ℕ) (hp : p.Prime) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * p ^ 2 ∧ b k = p := by
  by_cases hs : p < 29947
  · exact h1 p hp hs
  · exact h2 p hp (by omega)

theorem survivor_prime (h1 : H1) (h2 : H2) (n : ℕ) (hn : n ∈ sievedIndices) :
    (b n).Prime := by
  rcases hn with ⟨hn₁, hn₀, hprevious⟩
  by_cases hn₃ : n < 3
  · interval_cases n <;> decide
  have hpos : 0 < b n := by
    by_contra! hz
    have he : b n = 0 := by omega
    exact (hprevious 1 ⟨by decide, by omega, by decide⟩) (by rw [he]; exact dvd_zero _)
  by_contra hc
  let p := (b n).minFac
  have hp : p.Prime := Nat.minFac_prime hn₀
  have hsq : p ^ 2 ≤ b n := Nat.minFac_sq_le_self hpos hc
  have hbound := twice_b_lt (by omega : 3 ≤ n)
  obtain ⟨k, hk₁, hk₂, hbk⟩ := occurs h1 h2 p hp
  have hkn : k < n := by omega
  exact (hprevious k ⟨hk₁, hkn, by rw [hbk]; exact hp.ne_one⟩)
    (by rw [hbk]; exact Nat.minFac_dvd _)

theorem main : H1 → H2 → type_of% @OeisA250131.conjecture_2 := by
  intro h1 h2
  ext p
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact survivor_prime h1 h2 n hn
  · intro hp
    obtain ⟨k, hk₁, -, hbk⟩ := occurs h1 h2 p hp
    exact least_mem p hp ⟨k, hk₁, hbk⟩

end OMA.R_OeisA250131_conjecture_2_R2
