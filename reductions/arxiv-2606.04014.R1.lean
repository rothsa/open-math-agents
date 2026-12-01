import OMAStatements.S_arxiv_2606_04014

-- Reduction arxiv-2606.04014.R1 of Bounds on the F-Pure Threshold of Isolated Hypersurface Singularities
-- Credit: @rothsa
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Split of Conjecture 1.2 of arXiv:2606.04014. Writing t = min 1 (n / (1 + μ^(1/n))):
--   * n ≥ p + 2 is proved below: there the bound t - (n - 1 - t)/p is ≤ 0 (as t ≤ 1),
--     while the F-pure threshold, a supremum of nonnegative reals, is ≥ 0.
--   * large Milnor number, (n p + 1)^n ≤ (n - 1)^n μ, is proved below: then μ^(1/n) ≥ (n p + 1)/(n - 1),
--     so t ≤ (n - 1)/(p + 1) and the bound is again ≤ 0.
--   So only finitely many Milnor numbers μ < ((n p + 1)/(n - 1))^n remain for each (p, n):
--   * H1: n = 2, μ < (2p + 1)^2 (plane curves; Theorem 1.3(2) / Theorem 5.1 of the paper: known).
--   * H2: n = p + 1, p^(p+1) μ < (p^2 + p + 1)^(p+1) (Proposition 2.29 of the paper: known).
--   * H3: 3 ≤ n ≤ p, (n - 1)^n μ < (n p + 1)^n: the open part of the conjecture.

namespace OMA.R_arxiv_2606_04014_R1

open OMA.S_arxiv_2606_04014

/-- Plane curves (n = 2) with small Milnor number. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p],
      ∀ f : Series K 2, f ∈ (variablePowerIdeal 1 : Ideal (Series K 2)) ^ 2 →
        Module.Finite K (MilnorAlgebra f) →
        Module.finrank K (MilnorAlgebra f) < (2 * p + 1) ^ 2 →
        let μ := Module.finrank K (MilnorAlgebra f)
        let t : ℝ := min 1 ((2 : ℝ) / (1 + Real.rpow (μ : ℝ) (1 / (2 : ℝ))))
        t - ((2 : ℝ) - 1 - t) / (p : ℝ) ≤ fPureThreshold p f

/-- One more variable than the characteristic (n = p + 1), small Milnor number. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p],
      ∀ f : Series K (p + 1), f ∈ (variablePowerIdeal 1 : Ideal (Series K (p + 1))) ^ 2 →
        Module.Finite K (MilnorAlgebra f) →
        p ^ (p + 1) * Module.finrank K (MilnorAlgebra f) < ((p + 1) * p + 1) ^ (p + 1) →
        let μ := Module.finrank K (MilnorAlgebra f)
        let t : ℝ := min 1 (((p + 1 : ℕ) : ℝ) / (1 + Real.rpow (μ : ℝ) (1 / ((p + 1 : ℕ) : ℝ))))
        t - (((p + 1 : ℕ) : ℝ) - 1 - t) / (p : ℝ) ≤ fPureThreshold p f

/-- The open range 3 ≤ n ≤ p, small Milnor number. -/
def H3 : Prop :=
  ∀ (p : ℕ), p.Prime →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (n : ℕ), 3 ≤ n → n ≤ p →
      ∀ f : Series K n, f ∈ (variablePowerIdeal 1 : Ideal (Series K n)) ^ 2 →
        Module.Finite K (MilnorAlgebra f) →
        (n - 1) ^ n * Module.finrank K (MilnorAlgebra f) < (n * p + 1) ^ n →
        let μ := Module.finrank K (MilnorAlgebra f)
        let t : ℝ := min 1 ((n : ℝ) / (1 + Real.rpow (μ : ℝ) (1 / (n : ℝ))))
        t - ((n : ℝ) - 1 - t) / (p : ℝ) ≤ fPureThreshold p f

/-- The F-pure threshold is nonnegative. -/
theorem fPureThreshold_nonneg {K : Type} [Field K] {n : ℕ} (p : ℕ) (f : Series K n) :
    0 ≤ fPureThreshold p f :=
  Real.iSup_nonneg fun e => div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

/-- When t (p + 1) ≤ n - 1 the conjectured bound is nonpositive. -/
theorem bound_nonpos_of {p n : ℕ} (hp : 0 < p) {t : ℝ} (ht : t * ((p : ℝ) + 1) ≤ (n : ℝ) - 1) :
    t - ((n : ℝ) - 1 - t) / (p : ℝ) ≤ 0 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [sub_nonpos, le_div_iff₀ hp']
  nlinarith

/-- When n ≥ p + 2 the conjectured bound is nonpositive, hence holds. -/
theorem bound_nonpos {p n : ℕ} (hp : 0 < p) (hn : p + 2 ≤ n) {t : ℝ} (ht : t ≤ 1) :
    t - ((n : ℝ) - 1 - t) / (p : ℝ) ≤ 0 := by
  have hn' : (p : ℝ) + 2 ≤ n := by exact_mod_cast hn
  have hp' : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  refine bound_nonpos_of hp ?_
  nlinarith

/-- When the Milnor number is large, (n p + 1)^n ≤ (n - 1)^n μ, the bound is nonpositive. -/
theorem bound_nonpos_of_large {p n μ : ℕ} (hp : 0 < p) (hn : 2 ≤ n)
    (hμ : (n * p + 1) ^ n ≤ (n - 1) ^ n * μ) :
    min 1 ((n : ℝ) / (1 + Real.rpow (μ : ℝ) (1 / (n : ℝ)))) -
      ((n : ℝ) - 1 - min 1 ((n : ℝ) / (1 + Real.rpow (μ : ℝ) (1 / (n : ℝ))))) / (p : ℝ) ≤ 0 := by
  apply bound_nonpos_of hp
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hm1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  set c : ℝ := ((n : ℝ) * p + 1) / ((n : ℝ) - 1) with hc_def
  have hc0 : 0 ≤ c := by positivity
  have hμR : ((n : ℝ) * p + 1) ^ n ≤ ((n : ℝ) - 1) ^ n * (μ : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).2 hμ
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at this
    exact this
  have hcn : c ^ n ≤ (μ : ℝ) := by
    rw [hc_def, div_pow, div_le_iff₀ (pow_pos hm1 n)]
    linarith [mul_comm (((n : ℝ) - 1) ^ n) (μ : ℝ)]
  have hroot : c ≤ Real.rpow (μ : ℝ) (1 / (n : ℝ)) := by
    have hn0 : n ≠ 0 := by omega
    have h1 : (c ^ n) ^ ((n : ℝ)⁻¹) = c := Real.pow_rpow_inv_natCast hc0 hn0
    have h2 : (c ^ n) ^ ((n : ℝ)⁻¹) ≤ (μ : ℝ) ^ ((n : ℝ)⁻¹) :=
      Real.rpow_le_rpow (pow_nonneg hc0 n) hcn (by positivity)
    rw [h1] at h2
    rw [one_div]
    exact h2
  have hkey : (n : ℝ) / (1 + c) * ((p : ℝ) + 1) = (n : ℝ) - 1 := by
    rw [hc_def]
    field_simp
    ring
  have hrpow0 : 0 ≤ Real.rpow (μ : ℝ) (1 / (n : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg μ) _
  have hle : (n : ℝ) / (1 + Real.rpow (μ : ℝ) (1 / (n : ℝ))) ≤ (n : ℝ) / (1 + c) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  calc min 1 ((n : ℝ) / (1 + Real.rpow (μ : ℝ) (1 / (n : ℝ)))) * ((p : ℝ) + 1)
      ≤ (n : ℝ) / (1 + c) * ((p : ℝ) + 1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (min_le_right _ _).trans hle
    _ = (n : ℝ) - 1 := hkey

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2606_04014.main := by
  intro h1 h2 h3 p hp K _ _ _ n hn f hf hfin
  by_cases hbig : p + 2 ≤ n
  · intro μ t
    exact (bound_nonpos hp.pos hbig (min_le_left _ _)).trans (fPureThreshold_nonneg p f)
  · by_cases hlarge : (n * p + 1) ^ n ≤ (n - 1) ^ n * Module.finrank K (MilnorAlgebra f)
    · intro μ t
      exact (bound_nonpos_of_large hp.pos hn hlarge).trans (fPureThreshold_nonneg p f)
    · have hsmall := Nat.lt_of_not_le hlarge
      by_cases h2n : n = 2
      · subst h2n
        exact h1 p hp K f hf hfin (by simpa using hsmall)
      · by_cases hpn : n = p + 1
        · subst hpn
          exact h2 p hp K f hf hfin (by simpa using hsmall)
        · exact h3 p hp K n (by omega) (by omega) f hf hfin hsmall

end OMA.R_arxiv_2606_04014_R1
