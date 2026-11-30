import OMAStatements.S_arxiv_2609_13630

-- Problem: Minimum central circles: an effective characterization of the global asymptotic constant
-- Upstream: formal-conjectures statements/arxiv-2609.13630.lean:0 (declaration OMA.S_arxiv_2609_13630.main)
-- Credit: @rothsa (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S2609Aux

theorem core (μ ν r a b u₁ u₂ u₃ h₁ h₂ h₃ N G : ℝ)
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hu₃ : 0 ≤ u₃) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) (hh₃ : 0 ≤ h₃)
    (hc₁ : h₁ + h₂ ≤ a) (hc₂ : h₂ + h₃ ≤ b) (ha : u₁ + u₂ = a) (hb : u₂ + u₃ = b)
    (key : N - r * G = μ * (h₁ + h₂ - a) + ν * (h₂ + h₃ - b)
        - 8 * ((h₁ - u₁)^2 * (h₁ + 2*u₁) + (h₂ - u₂)^2 * (h₂ + 2*u₂)
          + (h₃ - u₃)^2 * (h₃ + 2*u₃))) :
    N ≤ r * G ∧ (N = r * G → h₁ = u₁ ∧ h₂ = u₂ ∧ h₃ = u₃) := by
  have t₁ : 0 ≤ (h₁ - u₁)^2 * (h₁ + 2*u₁) := by positivity
  have t₂ : 0 ≤ (h₂ - u₂)^2 * (h₂ + 2*u₂) := by positivity
  have t₃ : 0 ≤ (h₃ - u₃)^2 * (h₃ + 2*u₃) := by positivity
  have m₁ : μ * (h₁ + h₂ - a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ (by linarith)
  have m₂ : ν * (h₂ + h₃ - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hν (by linarith)
  refine ⟨by linarith, fun he => ?_⟩
  have z₁ : (h₁ - u₁)^2 * (h₁ + 2*u₁) = 0 := le_antisymm (by linarith) t₁
  have z₂ : (h₂ - u₂)^2 * (h₂ + 2*u₂) = 0 := le_antisymm (by linarith) t₂
  have z₃ : (h₃ - u₃)^2 * (h₃ + 2*u₃) = 0 := le_antisymm (by linarith) t₃
  have e : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x - y)^2 * (x + 2*y) = 0 → x = y := by
    intro x y hx hy h
    rcases mul_eq_zero.mp h with h | h
    · have : x - y = 0 := pow_eq_zero_iff two_ne_zero |>.mp h
      linarith
    · linarith
  exact ⟨e _ _ hh₁ hu₁ z₁, e _ _ hh₂ hu₂ z₂, e _ _ hh₃ hu₃ z₃⟩

theorem keyId (D₁ D₂ D₃ a b u₁ u₂ u₃ r μ ν h₁ h₂ h₃ : ℝ)
    (ha : u₁ + u₂ = a) (hb : u₂ + u₃ = b)
    (hu : u₁ * D₁ + u₂ * D₂ + u₃ * D₃ - 8 * (u₁^3 + u₂^3 + u₃^3)
      = r * (16 + 432 * (u₁ + u₂ + u₃)))
    (hD₁ : D₁ - 24*u₁^2 - 432*r = μ) (hD₂ : D₂ - 24*u₂^2 - 432*r = μ + ν)
    (hD₃ : D₃ - 24*u₃^2 - 432*r = ν) :
    (h₁ * D₁ + h₂ * D₂ + h₃ * D₃ - 8 * (h₁^3 + h₂^3 + h₃^3))
      - r * (16 + 432 * (h₁ + h₂ + h₃)) =
      μ * (h₁ + h₂ - a) + ν * (h₂ + h₃ - b)
        - 8 * ((h₁ - u₁)^2 * (h₁ + 2*u₁) + (h₂ - u₂)^2 * (h₂ + 2*u₂)
          + (h₃ - u₃)^2 * (h₃ + 2*u₃)) := by
  linear_combination hu + (h₁ - u₁) * hD₁ + (h₂ - u₂) * hD₂ + (h₃ - u₃) * hD₃
    - μ * ha - ν * hb

end OMA.S2609Aux

open OMA.S_arxiv_2609_13630 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_13630.main := by
  intro D₁ D₂ D₃ a b u₁ u₂ u₃ r μ ν hu₁ hu₂ hu₃ hr hμ hν ha hb hu hD₁ hD₂ hD₃
    h₁ h₂ h₃ hh₁ hh₂ hh₃ hc₁ hc₂
  dsimp only
  have key : gainNumerator D₁ D₂ D₃ h₁ h₂ h₃ - r * gainDenominator h₁ h₂ h₃ =
      μ * (h₁ + h₂ - a) + ν * (h₂ + h₃ - b)
        - 8 * ((h₁ - u₁)^2 * (h₁ + 2*u₁) + (h₂ - u₂)^2 * (h₂ + 2*u₂)
          + (h₃ - u₃)^2 * (h₃ + 2*u₃)) :=
    OMA.S2609Aux.keyId D₁ D₂ D₃ a b u₁ u₂ u₃ r μ ν h₁ h₂ h₃ ha hb hu hD₁ hD₂ hD₃
  have hden : 0 < gainDenominator h₁ h₂ h₃ := by
    unfold gainDenominator; positivity
  generalize hN : gainNumerator D₁ D₂ D₃ h₁ h₂ h₃ = N at key ⊢
  generalize hG : gainDenominator h₁ h₂ h₃ = G at key hden ⊢
  obtain ⟨hle, heq⟩ := OMA.S2609Aux.core μ ν r a b u₁ u₂ u₃ h₁ h₂ h₃ N G
    hu₁ hu₂ hu₃ hμ hν hh₁ hh₂ hh₃ hc₁ hc₂ ha hb key
  have hrd : 0 < r * G := mul_pos hr hden
  have hpd : 0 < Real.pi * G := mul_pos Real.pi_pos hden
  have hrpi : r / Real.pi = (r * G) / (Real.pi * G) := by
    rw [mul_div_mul_right _ _ hden.ne']
  rw [hrpi]
  refine ⟨div_le_div_of_nonneg_right (max_le hle hrd.le) hpd.le, ?_⟩
  rw [div_left_inj' hpd.ne']
  constructor
  · intro h
    apply heq
    rcases le_total N 0 with hn | hn
    · rw [max_eq_right hn] at h; exact absurd h.symm hrd.ne'
    · rwa [max_eq_left hn] at h
  · rintro ⟨rfl, rfl, rfl⟩
    have : N = r * G := by rw [← hN, ← hG]; exact hu
    rw [this, max_eq_left hrd.le]
