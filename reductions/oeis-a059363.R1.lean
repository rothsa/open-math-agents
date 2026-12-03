import OMAStatements.S_oeis_a059363

-- Reduction oeis-a059363.R1 of A059363: Lexicographically earliest increasing sequence of positive integers such that A001222(a(i)+a(j)) = A001222(a(i)) + A001222(a(j)) f
-- Credit: @rothsa
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target splits into two independent claims about the greedy acceptance predicate:
-- * H1: infinitely many integers are accepted (otherwise `Nat.nth` falls back to 0 and Ω 0 = 0);
-- * H2: every accepted integer k > 2 has at most two prime factors with multiplicity.
-- The matching lower bound Ω k ≥ 2 is proved here: 1 is always accepted earlier, so an accepted
-- k > 2 satisfies Ω (k + 1) = Ω k, and k prime would make k and k + 1 two consecutive primes > 2.

namespace OMA.R_oeis_a059363_R1

open scoped ArithmeticFunction.Omega
open OMA.S_oeis_a059363

/-- Infinitely many positive integers are accepted by the greedy rule. -/
def H1 : Prop := {k : ℕ | accepted k}.Infinite

/-- Every accepted integer beyond 2 has at most two prime factors counted with multiplicity. -/
def H2 : Prop := ∀ k : ℕ, accepted k → 2 < k → Ω k ≤ 2

lemma mem_le : ∀ b x, x ∈ acceptedThrough b → x ≤ b := by
  intro b
  induction b with
  | zero => intro x hx; simp [acceptedThrough] at hx
  | succ b ih =>
    intro x hx
    simp only [acceptedThrough] at hx
    split_ifs at hx with h
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact le_rfl
      · exact (ih x hx).trans (Nat.le_succ b)
    · exact (ih x hx).trans (Nat.le_succ b)

lemma mono (b : ℕ) : ∀ c x, x ∈ acceptedThrough b → x ∈ acceptedThrough (b + c) := by
  intro c
  induction c with
  | zero => intro x hx; simpa using hx
  | succ c ih =>
    intro x hx
    have := ih x hx
    rw [← Nat.add_assoc]
    simp only [acceptedThrough]
    split_ifs
    · exact List.mem_cons_of_mem _ this
    · exact this

lemma one_mem : 1 ∈ acceptedThrough 1 := by decide

lemma zero_not_accepted : ¬ accepted 0 := by simp [accepted, acceptedThrough]

/-- An accepted k ≥ 2 satisfies the pair-sum condition with the earlier accepted 1. -/
lemma omega_succ (k : ℕ) (hk : accepted k) (h2 : 2 ≤ k) : Ω (1 + k) = Ω k := by
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
  have hk' : b + 1 ∈ acceptedThrough (b + 1) := hk
  simp only [acceptedThrough] at hk'
  have h1 : 1 ∈ acceptedThrough b := by
    have := mono 1 (b - 1) 1 one_mem
    rwa [show 1 + (b - 1) = b by omega] at this
  split_ifs at hk' with h
  · have := List.all_eq_true.mp h 1 h1
    simpa [ArithmeticFunction.cardFactors_one] using this
  · exact absurd (mem_le b _ hk') (by omega)

lemma two_le_omega (k : ℕ) (hk : accepted k) (h2 : 2 < k) : 2 ≤ Ω k := by
  by_contra hlt
  have hpos : Ω k ≠ 0 := by
    rw [Ne, ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one]; omega
  have hp : k.Prime := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp (by omega)
  have hs := omega_succ k hk (by omega)
  have hq : (k + 1).Prime := by
    rw [← ArithmeticFunction.cardFactors_eq_one_iff_prime, Nat.add_comm, hs]; omega
  rcases hp.eq_one_or_self_of_dvd 2 (by
      rcases Nat.even_or_odd k with he | ho
      · exact even_iff_two_dvd.mp he
      · exfalso
        have := hq.eq_one_or_self_of_dvd 2 (even_iff_two_dvd.mp (ho.add_one))
        omega) with h | h <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a059363.main := by
  intro h1 h2 n hn
  have hmono : StrictMono (Nat.nth accepted) := Nat.nth_strictMono h1
  have h0 : 1 ≤ Nat.nth accepted 0 := by
    rcases Nat.eq_zero_or_pos (Nat.nth accepted 0) with h | h
    · exact absurd (h ▸ Nat.nth_mem_of_infinite h1 0) zero_not_accepted
    · exact h
  have hge : (n - 1) + Nat.nth accepted 0 ≤ Nat.nth accepted (n - 1 + 0) :=
    hmono.add_le_nat (n - 1) 0
  have hk : accepted (a n) := Nat.nth_mem_of_infinite h1 (n - 1)
  have hgt : 2 < a n := by
    simp only [a]; simp only [Nat.add_zero] at hge; omega
  exact le_antisymm (h2 _ hk hgt) (two_le_omega _ hk hgt)

end OMA.R_oeis_a059363_R1
