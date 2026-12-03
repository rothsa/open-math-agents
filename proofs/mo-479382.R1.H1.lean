import OMAReductions.R_mo_479382_R1

-- Step H1 of reduction mo-479382.R1 (first moment, CRT count).
-- Credit: @rothsa

/-- Generic first-moment lower bound: `L * ∏ W_p ≤ ∑_{a<M} #{x ∈ [a, a+L) : 1 ≤ x mod p ≤ W_p ∀ p}`. -/
lemma first_moment (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (W : ℕ → ℕ)
    (hW : ∀ p ∈ P, W p < p) (L : ℕ) :
    (L : ℤ) * ∏ p ∈ P, (W p : ℤ) ≤
      ∑ a ∈ Finset.range (∏ p ∈ P, p),
        (((Finset.Ico (a : ℤ) (a + L)).filter (fun x : ℤ => ∀ p ∈ P,
          1 ≤ x % (p : ℤ) ∧ x % (p : ℤ) ≤ (W p : ℤ))).card : ℤ) := by
  classical
  set M := ∏ p ∈ P, p with hM
  have hMpos : 0 < M := Finset.prod_pos fun p hp => (hP p hp).pos
  have hMz : (0 : ℤ) < M := by exact_mod_cast hMpos
  have hs : ∀ i ∈ P, (id i : ℕ) ≠ 0 := fun i hi => (hP i hi).ne_zero
  have pp : Set.Pairwise (P : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (hP p hp) (hP q hq)).mpr hne
  let af : ((p : ℕ) → p ∈ P → ℕ) → ℕ → ℕ := fun f p => if h : p ∈ P then f p h else 0
  let y : ((p : ℕ) → p ∈ P → ℕ) → ℕ := fun f =>
    (Nat.chineseRemainderOfFinset (af f) id P hs pp : ℕ)
  have hy : ∀ f, ∀ p ∈ P, y f ≡ af f p [MOD p] := fun f p hp =>
    (Nat.chineseRemainderOfFinset (af f) id P hs pp).2 p hp
  set T := Finset.range L ×ˢ P.pi (fun p => Finset.Icc 1 (W p)) with hT
  set S := (Finset.range M).sigma (fun a : ℕ => (Finset.Ico (a : ℤ) (a + L)).filter
    (fun x : ℤ => ∀ p ∈ P, 1 ≤ x % (p : ℤ) ∧ x % (p : ℤ) ≤ (W p : ℤ))) with hS
  let A : ℕ × ((p : ℕ) → p ∈ P → ℕ) → ℕ := fun t => (((y t.2 : ℤ) - t.1) % (M : ℤ)).toNat
  have hA : ∀ t, ((A t : ℕ) : ℤ) = ((y t.2 : ℤ) - t.1) % (M : ℤ) := fun t =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hMz.ne')
  let φ : ℕ × ((p : ℕ) → p ∈ P → ℕ) → (Σ _ : ℕ, ℤ) := fun t => ⟨A t, (A t : ℤ) + t.1⟩
  -- the residues of the point
  have hres : ∀ t ∈ T, ∀ p (hp : p ∈ P), ((A t : ℤ) + t.1) % (p : ℤ) = (t.2 p hp : ℤ) := by
    intro t ht p hp
    have ht2 := (Finset.mem_product.mp ht).2
    have hf := Finset.mem_pi.mp ht2 p hp
    rw [Finset.mem_Icc] at hf
    have hdvd : (p : ℤ) ∣ (M : ℤ) := by exact_mod_cast Finset.dvd_prod_of_mem _ hp
    obtain ⟨m, hm⟩ := hdvd
    have e1 : (A t : ℤ) + t.1 = (y t.2 : ℤ) + (p : ℤ) * (-(m * (((y t.2 : ℤ) - t.1) / M))) := by
      rw [hA, Int.emod_def, hm]; ring
    rw [e1, Int.add_mul_emod_self_left]
    have h2 : y t.2 % p = af t.2 p := by
      rw [hy t.2 p hp]
      simp only [af, dif_pos hp]
      exact Nat.mod_eq_of_lt (lt_of_le_of_lt hf.2 (hW p hp))
    have h3 : af t.2 p = t.2 p hp := by simp only [af, dif_pos hp]
    rw [h3] at h2
    exact_mod_cast h2
  have hmaps : ∀ t ∈ T, φ t ∈ S := by
    intro t ht
    have hi := Finset.mem_range.mp (Finset.mem_product.mp ht).1
    have ht2 := (Finset.mem_product.mp ht).2
    simp only [hS, φ, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨?_, ⟨by omega, by omega⟩, ?_⟩
    · have h1 := Int.emod_lt_of_pos ((y t.2 : ℤ) - t.1) hMz
      have h2 := hA t
      omega
    · intro p hp
      rw [hres t ht p hp]
      have hf := Finset.mem_pi.mp ht2 p hp
      rw [Finset.mem_Icc] at hf
      constructor <;> omega
  have hinj : Set.InjOn φ T := by
    intro t ht t' ht' h
    simp only [φ, Sigma.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h2' : (A t : ℤ) + t.1 = (A t' : ℤ) + t'.1 := by simpa using h2
    have hi : t.1 = t'.1 := by
      have : (A t : ℤ) = A t' := by exact_mod_cast h1
      omega
    have hf : t.2 = t'.2 := by
      funext p hp
      have e : ((A t : ℤ) + t.1) % (p : ℤ) = ((A t' : ℤ) + t'.1) % (p : ℤ) := by rw [h2']
      rw [hres t ht p hp, hres t' ht' p hp] at e
      exact_mod_cast e
    exact Prod.ext hi hf
  have hle := Finset.card_le_card_of_injOn φ hmaps hinj
  have hcT : T.card = L * ∏ p ∈ P, W p := by
    simp [hT, Finset.card_product, Finset.card_pi]
  rw [hcT, hS, Finset.card_sigma] at hle
  exact_mod_cast hle

theorem OMA.solution : OMA.R_mo_479382_R1.H1 := by

  intro k δ L hδ
  have hprime : ∀ p ∈ OMA.S_mo_479382.bigPrimes k, p.Prime := by
    intro p hp
    simp only [OMA.S_mo_479382.bigPrimes, Finset.mem_filter] at hp
    exact hp.2.1
  have hW : ∀ p ∈ OMA.S_mo_479382.bigPrimes k, ⌊(p : ℝ) ^ (1 - δ) / 2⌋₊ < p := by
    intro p hp
    have h1p : (1 : ℝ) < p := by exact_mod_cast (hprime p hp).one_lt
    have hlt : (p : ℝ) ^ (1 - δ) < p := by
      calc (p : ℝ) ^ (1 - δ) < (p : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt h1p (by linarith)
        _ = p := Real.rpow_one _
    have hnn : 0 ≤ (p : ℝ) ^ (1 - δ) / 2 := by positivity
    have := Nat.floor_le hnn
    have hpos : 0 < (p : ℝ) ^ (1 - δ) := by positivity
    have : (⌊(p : ℝ) ^ (1 - δ) / 2⌋₊ : ℝ) < p := by linarith
    exact_mod_cast this
  exact first_moment _ hprime _ hW L
