import OMAStatements.S_mo_232728

-- Reduction mo-232728.R1 of Proving the non-degeneracy of the critical points of the potential function for a certain vector field with $ n $ point-singularities
-- Credit: @rothsa
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The case α = 2 is proved here: identifying ℝ² with ℂ by a linear isometry, the field becomes
-- the complex conjugate of the rational function G(z) = ∑ q_i / (z - p_i). G is analytic on the
-- connected set ℂ minus the p_i and is not identically zero there (Re G > 0 far to the right), so
-- by the identity theorem its zeros are isolated. The cases 1 < α < 2 (H1) and α > 2 (H2) remain.

namespace OMA.R_mo_232728_R1

open OMA.S_mo_232728
open scoped Topology

/-- The case `1 < α < 2`. -/
def H1 : Prop :=
  ∀ α : ℝ, 1 < α → α < 2 → ∀ n : ℕ, 2 ≤ n →
    ∀ p : Fin n → EuclideanSpace ℝ (Fin 2), Function.Injective p →
    ∀ q : Fin n → ℝ, (∀ i, 0 < q i) →
    ∀ c : EuclideanSpace ℝ (Fin 2), IsCriticalPoint α p q c →
      ∀ᶠ x in 𝓝[≠] c, ¬ IsCriticalPoint α p q x

/-- The case `α > 2`. -/
def H2 : Prop :=
  ∀ α : ℝ, 2 < α → ∀ n : ℕ, 2 ≤ n →
    ∀ p : Fin n → EuclideanSpace ℝ (Fin 2), Function.Injective p →
    ∀ q : Fin n → ℝ, (∀ i, 0 < q i) →
    ∀ c : EuclideanSpace ℝ (Fin 2), IsCriticalPoint α p q c →
      ∀ᶠ x in 𝓝[≠] c, ¬ IsCriticalPoint α p q x

lemma smul_eq_conj (r : ℝ) (ζ : ℂ) :
    (r / ‖ζ‖ ^ (2 : ℝ)) • ζ = (starRingEnd ℂ) ((r : ℂ) / ζ) := by
  rcases eq_or_ne ζ 0 with rfl | hζ
  · simp
  rw [Real.rpow_two, Complex.sq_norm]
  have hn : (Complex.normSq ζ : ℂ) ≠ 0 := by
    exact_mod_cast (Complex.normSq_pos.mpr hζ).ne'
  rw [map_div₀, Complex.conj_ofReal, Complex.real_smul]
  have hc : (starRingEnd ℂ) ζ ≠ 0 := by simpa using hζ
  rw [Complex.ofReal_div]
  field_simp
  rw [mul_assoc, Complex.mul_conj]

lemma crit_two_iff {n : ℕ} (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ)
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) (q : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    IsCriticalPoint 2 p q x ↔
      (∀ i, e x ≠ e (p i)) ∧ ∑ i, (q i : ℂ) / (e x - e (p i)) = 0 := by
  unfold IsCriticalPoint
  apply and_congr
  · exact forall_congr' (fun i => (e.injective.ne_iff).symm)
  · rw [← e.map_eq_zero_iff, map_sum]
    have : ∀ i, e ((q i / ‖x - p i‖ ^ (2 : ℝ)) • (x - p i)) =
        (starRingEnd ℂ) ((q i : ℂ) / (e x - e (p i))) := by
      intro i
      rw [map_smul, map_sub, ← smul_eq_conj, ← map_sub, e.norm_map]
    simp_rw [this, ← map_sum]
    exact map_eq_zero _

lemma case_two {n : ℕ} (hn : 2 ≤ n) (p : Fin n → EuclideanSpace ℝ (Fin 2)) (q : Fin n → ℝ)
    (hq : ∀ i, 0 < q i) (c : EuclideanSpace ℝ (Fin 2)) (hc : IsCriticalPoint 2 p q c) :
    ∀ᶠ x in 𝓝[≠] c, ¬ IsCriticalPoint 2 p q x := by
  set e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm with he
  set w : Fin n → ℂ := fun i => e (p i) with hw
  set G : ℂ → ℂ := ∑ i, fun z => (q i : ℂ) / (z - w i) with hG
  have hGz : ∀ z, G z = ∑ i, (q i : ℂ) / (z - w i) := by
    intro z; rw [hG, Finset.sum_apply]
  set U : Set ℂ := (Set.range w)ᶜ with hU
  have hUc : IsPreconnected U :=
    ((Set.finite_range w).countable.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  have hGa : AnalyticOnNhd ℂ G U := by
    apply Finset.analyticOnNhd_sum
    intro i _ z hz
    apply analyticAt_const.div (analyticAt_id.sub analyticAt_const)
    intro h0
    exact hz ⟨i, (sub_eq_zero.mp h0).symm⟩
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  simp only [not_not] at hcon
  have hfreq : ∃ᶠ z in 𝓝[≠] (e c), G z = 0 := by
    have hmap := e.toHomeomorph.map_punctured_nhds_eq c
    rw [show e.toHomeomorph c = e c from rfl] at hmap
    rw [← hmap, Filter.frequently_map]
    refine hcon.mono (fun x hx => ?_)
    rw [show e.toHomeomorph x = e x from rfl, hGz]
    exact ((crit_two_iff e p q x).mp hx).2
  have hcU : e c ∈ U := by
    rintro ⟨i, hi⟩
    exact ((crit_two_iff e p q c).mp hc).1 i hi.symm
  have hzero := hGa.eqOn_zero_of_preconnected_of_frequently_eq_zero hUc hcU hfreq
  set M : ℝ := 1 + ∑ i, ‖w i‖ with hM
  have hre : ∀ i, 1 ≤ ((M : ℂ) - w i).re := by
    intro i
    have h1 : (w i).re ≤ ‖w i‖ := Complex.re_le_norm (w i)
    have h2 : ‖w i‖ ≤ ∑ j, ‖w j‖ :=
      Finset.single_le_sum (f := fun j => ‖w j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    simp only [Complex.sub_re, Complex.ofReal_re]
    linarith
  have hMU : (M : ℂ) ∈ U := by
    rintro ⟨i, hi⟩
    have := hre i
    rw [hi, sub_self] at this
    norm_num at this
  have h0 := hzero hMU
  rw [hGz, Pi.zero_apply] at h0
  have hpos : 0 < (∑ i, (q i : ℂ) / ((M : ℂ) - w i)).re := by
    rw [Complex.re_sum]
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro i _
    have hne : (M : ℂ) - w i ≠ 0 := by
      intro h
      have := hre i
      rw [h] at this
      norm_num at this
    rw [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
    apply div_pos (mul_pos (hq i) (by linarith [hre i])) (Complex.normSq_pos.mpr hne)
  rw [h0] at hpos
  simp at hpos

theorem main : H1 → H2 → type_of% @OMA.S_mo_232728.main := by
  intro h1 h2 α hα n hn p hp q hq c hc
  rcases lt_trichotomy α 2 with h | h | h
  · exact h1 α hα h n hn p hp q hq c hc
  · subst h
    exact case_two hn p q hq c hc
  · exact h2 α h n hn p hp q hq c hc

end OMA.R_mo_232728_R1
