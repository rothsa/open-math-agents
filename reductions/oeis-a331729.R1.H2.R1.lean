import OMAReductions.R_oeis_a331729_R1

-- Reduction oeis-a331729.R1.H2.R1 of step oeis-a331729.R1.H2
-- Credit: @rothsa

/-!
# Two-gap bound for Ulam numbers: the case of a shrinking gap is proved

Write `g₀ = u(n-1) - u(n-2)`, `g₁ = u n - u(n-1)` and `g₂ = u(n+1) - u n`. The target is `u(n+2) < 2 u n`
for `n > 20`.

**Key lemma (`key`).** Take `1 ≤ j < n` and `t = u(n+1) + u j`. Any other representation `t = c + d`
with `c < d` Ulam numbers has `d ≤ u n` and therefore `c > u j`, so both `c` and `d` lie in
`(u j, u n]`. If no two Ulam numbers in that range sum to `t`, then `t` is a sum of two distinct
earlier terms in exactly one way, and `u(n+2) ≤ t`.

* `j = n-1`: the range `(u(n-1), u n]` contains only `u n`, so `u(n+1) + u(n-1)` is *always*
  uniquely represented. It is `< 2 u n` exactly when `g₂ < g₁`.
* `j = n-2`: the only possible competitor is `u(n-1) + u n`, which equals `t` iff `g₂ = g₀`.
  The candidate is `< 2 u n` iff `g₂ < g₁ + g₀`.

So the bound is **proved** whenever `g₂ < g₁`, or `g₂ < g₁ + g₀` with `g₂ ≠ g₀`. Numerically
(Ulam numbers up to `3·10⁴`, `21 ≤ n ≤ 2318`) the first case covers 1187 indices and the second 414,
leaving 717 indices (31%) for the hypotheses below. All of these were settled by the same candidate
`u(n+1) + u j` with some `n - j ≤ 29`, so `key` (proved and exported here) is the natural tool for
further splits.

* `H1`: the bound when `g₁ ≤ g₂ = g₀`.
* `H2`: the bound when `g₂ ≥ g₁ + g₀`.
-/

namespace OMA.R_oeis_a331729_R1_H2_R1
open OMA.S_oeis_a331729 OMA.R_oeis_a331729_R1

/-- Residual case A: the two gaps satisfy `g₁ ≤ g₂ = g₀`. -/
def H1 : Prop := ∀ n : ℕ, 20 < n → u n - u (n - 1) ≤ u (n + 1) - u n →
  u (n + 1) - u n = u (n - 1) - u (n - 2) → u (n + 2) < 2 * u n

/-- Residual case B: `g₂ ≥ g₁ + g₀`. -/
def H2 : Prop := ∀ n : ℕ, 20 < n → u n - u (n - 2) ≤ u (n + 1) - u n → u (n + 2) < 2 * u n

/-- Entries of `terms k` read off the reversed list. -/
theorem rev_getD (k i : ℕ) (hi : i < k + 2) : (terms k).reverse.getD i 0 = u (i + 1) := by
  rcases le_or_gt k (i + 1) with h | h
  · have := rev_stable k (i + 1 - k) i hi
    rw [show k + (i + 1 - k) = i + 1 by omega] at this
    simp only [u, show i + 1 - 1 = i by omega]
    exact this.symm
  · have := rev_stable (i + 1) (k - (i + 1)) i (by omega)
    rw [show i + 1 + (k - (i + 1)) = k by omega] at this
    simp only [u, show i + 1 - 1 = i by omega]
    exact this

/-- The entries of `terms k` are exactly `u 1, …, u (k+2)`. -/
theorem mem_terms (k a : ℕ) : a ∈ terms k ↔ ∃ i, 1 ≤ i ∧ i ≤ k + 2 ∧ u i = a := by
  rw [← List.mem_reverse, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hl : i < k + 2 := by simpa [terms_length] using hi
    refine ⟨i + 1, by omega, by omega, ?_⟩
    rw [← rev_getD k i hl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  · rintro ⟨i, h1, h2, rfl⟩
    have hl : i - 1 < (terms k).reverse.length := by simp [terms_length]; omega
    refine ⟨i - 1, hl, ?_⟩
    have := rev_getD k (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hl] at this
    exact this

theorem u_lt_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : u a < u b ↔ a < b := by
  constructor
  · intro h
    by_contra h'
    have := u_mono hb (not_lt.mp h')
    omega
  · intro h
    exact lt_of_lt_of_le (u_strict a ha) (u_mono (by omega) h)

/-- **Key lemma.** For `1 ≤ j < n`, the number `u (n+1) + u j` is an Ulam number candidate whose
only competing representations use two Ulam numbers in `(u j, u n]`; if there are none, then
`u (n+2) ≤ u (n+1) + u j`. -/
theorem key (n j : ℕ) (hj : 1 ≤ j) (hjn : j < n)
    (hpair : ∀ a b, j < a → a < b → b ≤ n → u a + u b ≠ u (n + 1) + u j) :
    u (n + 2) ≤ u (n + 1) + u j := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [show k + 1 + 2 = k + 3 by omega, u_succ_succ_succ]
  apply Nat.sInf_le
  obtain ⟨h, s, r, hk, -, -, hr⟩ := terms_shape k
  have hh : u (k + 2) = h := (u_head k h s r hk hr).1
  have huj : 1 ≤ u j := le_trans hj (u_ge j hj)
  refine ⟨?_, ?_⟩
  · rw [hk]; simp only [List.headD_cons]
    have e : u (k + 1 + 1) = h := hh
    omega
  · rw [Finset.card_eq_one]
    refine ⟨(u j, u (k + 2)), ?_⟩
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy, hsum⟩
      obtain ⟨a, ha1, ha2, rfl⟩ := (mem_terms k x).mp hx
      obtain ⟨b, hb1, hb2, rfl⟩ := (mem_terms k y).mp hy
      have hab : a < b := (u_lt_iff ha1 hb1).mp hxy
      rcases Nat.lt_or_ge b (k + 2) with hb | hb
      · -- `b ≤ n`
        rcases Nat.lt_or_ge j a with hja | hja
        · exact absurd hsum (hpair a b hja hab (by omega))
        · exfalso
          have h1 : u a ≤ u j := u_mono ha1 hja
          have h2 : u b ≤ u (k + 1) := u_mono hb1 (by omega)
          have h3 : u (k + 1) < u (k + 1 + 1) := u_strict (k + 1) (by omega)
          omega
      · have hb' : b = k + 2 := by omega
        subst hb'
        refine ⟨?_, rfl⟩
        show u a = u j
        have : u a + u (k + 2) = u (k + 1 + 1) + u j := hsum
        simp only [show k + 1 + 1 = k + 2 by omega] at this
        omega
    · rintro ⟨rfl, rfl⟩
      refine ⟨⟨(mem_terms k _).mpr ⟨j, hj, by omega, rfl⟩,
        (mem_terms k _).mpr ⟨k + 2, by omega, le_rfl, rfl⟩⟩, ?_, ?_⟩
      · exact (u_lt_iff hj (by omega)).mpr (by omega)
      · show u j + u (k + 2) = u (k + 1 + 1) + u j
        simp only [show k + 1 + 1 = k + 2 by omega]
        omega

/-- `u (n+1) + u (n-1)` is always an Ulam number candidate with a unique representation. -/
theorem case_prev (n : ℕ) (hn : 2 ≤ n) : u (n + 2) ≤ u (n + 1) + u (n - 1) :=
  key n (n - 1) (by omega) (by omega) (fun a b ha hab hb => by omega)

/-- `u (n+1) + u (n-2)` works unless `u (n-1) + u n` equals it. -/
theorem case_prev2 (n : ℕ) (hn : 3 ≤ n) (hne : u (n - 1) + u n ≠ u (n + 1) + u (n - 2)) :
    u (n + 2) ≤ u (n + 1) + u (n - 2) := by
  refine key n (n - 2) (by omega) (by omega) (fun a b ha hab hb => ?_)
  have : a = n - 1 := by omega
  have : b = n := by omega
  subst_vars
  exact hne

theorem main : H1 → H2 → OMA.R_oeis_a331729_R1.H2 := by
  intro h1 h2 n hn
  have s1 := u_strict (n - 2) (by omega)
  have s2 := u_strict (n - 1) (by omega)
  have s3 := u_strict n (by omega)
  rw [show n - 2 + 1 = n - 1 by omega] at s1
  rw [show n - 1 + 1 = n by omega] at s2
  by_cases hA : u (n + 1) - u n < u n - u (n - 1)
  · have := case_prev n (by omega)
    omega
  · push Not at hA
    by_cases hB : u n - u (n - 2) ≤ u (n + 1) - u n
    · exact h2 n hn hB
    · push Not at hB
      by_cases hC : u (n + 1) - u n = u (n - 1) - u (n - 2)
      · exact h1 n hn hA hC
      · have := case_prev2 n (by omega) (by omega)
        omega

end OMA.R_oeis_a331729_R1_H2_R1
