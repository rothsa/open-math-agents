import OMAStatements.S_mo_479382

-- Reduction mo-479382.R1 of Sieve method works for variant question?
-- Credit: @rothsa
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Idea (all shifts from half of the shifts). Let G' be the set of integers x with
-- 1 ≤ x mod p ≤ W_p := ⌊p^(1-δ)/2⌋ for every prime √k < p < k, L := ⌊M^ε/2⌋, and
-- N(a) := #(G' ∩ [a, a+L)). If more than half of the residues a mod M have N(a) > 0, then for
-- every c there are such a₁, a₂ with a₁ + a₂ ≡ c (mod M); the sum x₁ + x₂ of the two points has
-- residues s + t ∈ [2, 2W_p] ⊆ [1, ⌈p^(1-δ)⌉] (no wrap-around, as 2W_p < p) and, shifted by a
-- multiple of M, lies in [c, c + 2L - 1) ⊆ [c, c + M^ε). By Cauchy–Schwarz (Paley–Zygmund),
-- #{a : N(a) > 0} ≥ (∑ N)² / ∑ N², so it suffices that
--   H1 (first moment, a CRT count; in fact ∑_{a<M} N(a) = L ∏ W_p exactly), and
--   H2 (second moment: M ∑_{a<M} N(a)² < 2 (L ∏ W_p)², i.e. Var N < (E N)² over shifts a mod M).
-- H2 is an averaged (upper-bound, sieve-type) statement; heuristically
-- M ∑ N² ≈ (L ∏ W_p)² (1 + 1/E N) with E N = L ∏ W_p / M = M^(ε-δ+o(1)).

namespace OMA.R_mo_479382_R1

def H1 : Prop :=
  ∀ (k : ℕ) (δ : ℝ) (L : ℕ), 0 < δ →
    (L : ℤ) * ∏ p ∈ OMA.S_mo_479382.bigPrimes k, (⌊(p : ℝ) ^ (1 - δ) / 2⌋₊ : ℤ) ≤
      ∑ a ∈ Finset.range (OMA.S_mo_479382.bigM k),
        (((Finset.Ico (a : ℤ) (a + L)).filter (fun x : ℤ => ∀ p ∈ OMA.S_mo_479382.bigPrimes k,
          1 ≤ x % (p : ℤ) ∧ x % (p : ℤ) ≤ (⌊(p : ℝ) ^ (1 - δ) / 2⌋₊ : ℤ))).card : ℤ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    (OMA.S_mo_479382.bigM k : ℤ) * ∑ a ∈ Finset.range (OMA.S_mo_479382.bigM k),
      (((Finset.Ico (a : ℤ) (a + ⌊(OMA.S_mo_479382.bigM k : ℝ) ^ ε / 2⌋₊)).filter
        (fun x : ℤ => ∀ p ∈ OMA.S_mo_479382.bigPrimes k,
          1 ≤ x % (p : ℤ) ∧ x % (p : ℤ) ≤ (⌊(p : ℝ) ^ (1 - δ) / 2⌋₊ : ℤ))).card : ℤ) ^ 2 <
    2 * ((⌊(OMA.S_mo_479382.bigM k : ℝ) ^ ε / 2⌋₊ : ℤ) *
      ∏ p ∈ OMA.S_mo_479382.bigPrimes k, (⌊(p : ℝ) ^ (1 - δ) / 2⌋₊ : ℤ)) ^ 2

/-- If more than half of the residues mod `M` lie in `B`, every residue is a sum of two of them. -/
lemma pigeon_sum (M : ℕ) (hM : 0 < M) (B : Finset ℕ) (hB : B ⊆ Finset.range M)
    (hcard : M < 2 * B.card) (c : ℤ) :
    ∃ a1 ∈ B, ∃ a2 ∈ B, (M : ℤ) ∣ (a1 : ℤ) + a2 - c := by
  classical
  have hMz : (0 : ℤ) < M := by exact_mod_cast hM
  set f : ℕ → ℕ := fun a => ((c - a) % (M : ℤ)).toNat with hf
  have hfv : ∀ a, ((f a : ℕ) : ℤ) = (c - a) % (M : ℤ) := by
    intro a
    simp only [hf]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ hMz.ne')
  have hfr : ∀ a, f a ∈ Finset.range M := by
    intro a
    rw [Finset.mem_range]
    have h1 := Int.emod_lt_of_pos (c - a) hMz
    have h2 := hfv a
    omega
  have hinj : Set.InjOn f B := by
    intro a ha a' ha' h
    have ha0 := Finset.mem_range.mp (hB ha)
    have ha0' := Finset.mem_range.mp (hB ha')
    have h' : (c - a) % (M : ℤ) = (c - a') % (M : ℤ) := by rw [← hfv, ← hfv, h]
    have hmod : (c - (a : ℤ)) ≡ (c - a') [ZMOD M] := h'
    have hmod2 : (a : ℤ) ≡ a' [ZMOD M] := by
      have := (Int.ModEq.refl c).sub hmod
      simpa using this
    have e1 : (a : ℤ) % M = a := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha0)
    have e2 : (a' : ℤ) % M = a' := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha0')
    have : (a : ℤ) = a' := by
      have := hmod2
      unfold Int.ModEq at this
      rw [e1, e2] at this
      exact this
    exact_mod_cast this
  by_contra hcon
  push_neg at hcon
  have hdisj : Disjoint B (B.image f) := by
    rw [Finset.disjoint_left]
    intro a2 ha2 him
    obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp him
    apply hcon a1 ha1 (f a1) ha2
    rw [hfv a1, Int.emod_def]
    exact ⟨-((c - a1) / M), by ring⟩
  have hsub : B ∪ B.image f ⊆ Finset.range M := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hB h
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h
      exact hfr y
  have hc1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj,
    Finset.card_range] at hc1
  omega

/-- The core: first and second moment bounds give a good point in every window of length `2L`. -/
lemma core (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (W : ℕ → ℕ) (L : ℕ)
    (hW : ∀ p ∈ P, 2 * W p < p) (N : ℕ → ℕ)
    (hN : ∀ a : ℕ, N a = ((Finset.Ico (a : ℤ) (a + L)).filter (fun x : ℤ => ∀ p ∈ P,
      1 ≤ x % (p : ℤ) ∧ x % (p : ℤ) ≤ (W p : ℤ))).card)
    (h1 : (L : ℤ) * ∏ p ∈ P, (W p : ℤ) ≤ ∑ a ∈ Finset.range (∏ p ∈ P, p), (N a : ℤ))
    (h2 : ((∏ p ∈ P, p : ℕ) : ℤ) * ∑ a ∈ Finset.range (∏ p ∈ P, p), (N a : ℤ) ^ 2 <
      2 * ((L : ℤ) * ∏ p ∈ P, (W p : ℤ)) ^ 2)
    (c : ℤ) :
    ∃ x : ℤ, c ≤ x ∧ x + 2 ≤ c + 2 * L ∧
      ∀ p ∈ P, 2 ≤ x % (p : ℤ) ∧ x % (p : ℤ) ≤ 2 * (W p : ℤ) := by
  classical
  set M := ∏ p ∈ P, p with hMdef
  have hM : 0 < M := Finset.prod_pos (fun p hp => (hP p hp).pos)
  set B := (Finset.range M).filter (fun a => 0 < N a) with hBdef
  set S1 := ∑ a ∈ Finset.range M, (N a : ℤ) with hS1
  set S2 := ∑ a ∈ Finset.range M, (N a : ℤ) ^ 2 with hS2
  set X := (L : ℤ) * ∏ p ∈ P, (W p : ℤ) with hX
  have hcs : S1 ^ 2 ≤ (B.card : ℤ) * S2 := by
    have e1 : S1 = ∑ a ∈ B, (N a : ℤ) := by
      rw [hS1, hBdef, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      split_ifs with h
      · rfl
      · have : N a = 0 := by omega
        simp [this]
    have e2 : ∑ a ∈ B, (N a : ℤ) ^ 2 ≤ S2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => sq_nonneg _)
    rw [e1]
    calc (∑ a ∈ B, (N a : ℤ)) ^ 2 ≤ (B.card : ℤ) * ∑ a ∈ B, (N a : ℤ) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ (B.card : ℤ) * S2 := by gcongr
  have hX0 : 0 ≤ X := by positivity
  have hXS : X ^ 2 ≤ S1 ^ 2 := by nlinarith
  have key : (M : ℤ) * S2 < (2 * (B.card : ℤ)) * S2 := by nlinarith
  have hS2nn : 0 ≤ S2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hBc : M < 2 * B.card := by
    have : (M : ℤ) < 2 * (B.card : ℤ) := lt_of_mul_lt_mul_right key hS2nn
    exact_mod_cast this
  obtain ⟨a1, ha1, a2, ha2, j, hj⟩ :=
    pigeon_sum M hM B (Finset.filter_subset _ _) hBc c
  have hpt : ∀ a ∈ B, ∃ x : ℤ, (a : ℤ) ≤ x ∧ x < a + L ∧
      ∀ p ∈ P, 1 ≤ x % (p : ℤ) ∧ x % (p : ℤ) ≤ (W p : ℤ) := by
    intro a ha
    have hpos := (Finset.mem_filter.mp ha).2
    rw [hN, Finset.card_pos] at hpos
    obtain ⟨x, hx⟩ := hpos
    rw [Finset.mem_filter, Finset.mem_Ico] at hx
    exact ⟨x, hx.1.1, hx.1.2, hx.2⟩
  obtain ⟨x1, hx1a, hx1b, hx1c⟩ := hpt a1 ha1
  obtain ⟨x2, hx2a, hx2b, hx2c⟩ := hpt a2 ha2
  set Mj := (M : ℤ) * j with hMj
  refine ⟨x1 + x2 - Mj, by linarith, by linarith, ?_⟩
  intro p hp
  have hdvd : (p : ℤ) ∣ (M : ℤ) := by exact_mod_cast Finset.dvd_prod_of_mem _ hp
  obtain ⟨m, hm⟩ := hdvd
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (hP p hp).pos
  have hWp : 2 * (W p : ℤ) < p := by exact_mod_cast hW p hp
  have e3 : (x1 + x2 - Mj) % (p : ℤ) = (x1 % p + x2 % p) % p := by
    have : x1 + x2 - Mj = x1 + x2 + (p : ℤ) * (-(m * j)) := by rw [hMj, hm]; ring
    rw [this, Int.add_mul_emod_self_left, Int.add_emod]
  have r1 := hx1c p hp
  have r2 := hx2c p hp
  have e4 : (x1 % p + x2 % p) % (p : ℤ) = x1 % p + x2 % p :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [e3, e4]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_479382.main := by
  intro h1 h2 ε hε
  obtain ⟨δ, hδ, hδε, K, hK⟩ := h2 ε hε
  refine ⟨δ, hδ, hδε, K, fun k hk a => ?_⟩
  have hprime : ∀ p ∈ OMA.S_mo_479382.bigPrimes k, p.Prime := by
    intro p hp
    simp only [OMA.S_mo_479382.bigPrimes, Finset.mem_filter] at hp
    exact hp.2.1
  have hWr : ∀ p ∈ OMA.S_mo_479382.bigPrimes k,
      2 * (⌊(p : ℝ) ^ (1 - δ) / 2⌋₊ : ℝ) ≤ (p : ℝ) ^ (1 - δ) := by
    intro p hp
    have hnn : 0 ≤ (p : ℝ) ^ (1 - δ) / 2 := by positivity
    have := Nat.floor_le hnn
    linarith
  have hlt : ∀ p ∈ OMA.S_mo_479382.bigPrimes k, (p : ℝ) ^ (1 - δ) < p := by
    intro p hp
    have h1p : (1 : ℝ) < p := by exact_mod_cast (hprime p hp).one_lt
    calc (p : ℝ) ^ (1 - δ) < (p : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt h1p (by linarith)
      _ = p := Real.rpow_one _
  have hW : ∀ p ∈ OMA.S_mo_479382.bigPrimes k, 2 * ⌊(p : ℝ) ^ (1 - δ) / 2⌋₊ < p := by
    intro p hp
    have : (2 * ⌊(p : ℝ) ^ (1 - δ) / 2⌋₊ : ℝ) < p := lt_of_le_of_lt (hWr p hp) (hlt p hp)
    exact_mod_cast this
  obtain ⟨x, hx1, hx2, hx3⟩ := core (OMA.S_mo_479382.bigPrimes k) hprime
    (fun p => ⌊(p : ℝ) ^ (1 - δ) / 2⌋₊) ⌊(OMA.S_mo_479382.bigM k : ℝ) ^ ε / 2⌋₊ hW _
    (fun a => rfl) (h1 k δ _ hδ) (hK k hk) a
  refine ⟨x, hx1, ?_, ?_⟩
  · have hLnn : 0 ≤ (OMA.S_mo_479382.bigM k : ℝ) ^ ε / 2 := by positivity
    have hL := Nat.floor_le hLnn
    have hx2' : (x : ℝ) + 2 ≤ (a : ℝ) + 2 * (⌊(OMA.S_mo_479382.bigM k : ℝ) ^ ε / 2⌋₊ : ℝ) := by
      exact_mod_cast hx2
    linarith
  · intro p hp
    obtain ⟨r1, r2⟩ := hx3 p hp
    refine ⟨by omega, ?_⟩
    have r2' : ((x % (p : ℤ) : ℤ) : ℝ) ≤ 2 * (⌊(p : ℝ) ^ (1 - δ) / 2⌋₊ : ℝ) := by
      exact_mod_cast r2
    have := Int.le_ceil ((p : ℝ) ^ (1 - δ))
    linarith [hWr p hp]

end OMA.R_mo_479382_R1
