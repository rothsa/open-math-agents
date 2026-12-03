import OMAReductions.R_oeis_a084760_R1

-- Step oeis-a084760.R1.H1: hypothesis H1 of reduction oeis-a084760.R1 (the greedy sequence exists)
-- Credit: @rothsa

/-!
Existence of the greedy sequence of A084760. The state after `k` steps is the pair
(current term, set of used gaps); the next term is the least squarefree `m` above the current
term whose gap is fresh, which exists because a large prime has a fresh gap.
-/

namespace GreedyExists

open OMA.S_oeis_a084760

lemma exists_next (S : Finset ℕ) (c : ℕ) : ∃ m, c < m ∧ Squarefree m ∧ m - c ∉ S := by
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (c + S.sup id + 1)
  refine ⟨p, by omega, hp.squarefree, ?_⟩
  intro hmem
  have := Finset.le_sup (f := id) hmem
  simp only [id] at this
  omega

noncomputable def nxt (S : Finset ℕ) (c : ℕ) : ℕ :=
  by classical exact Nat.find (exists_next S c)

lemma nxt_spec (S : Finset ℕ) (c : ℕ) :
    c < nxt S c ∧ Squarefree (nxt S c) ∧ nxt S c - c ∉ S := by
  classical
  unfold nxt
  convert Nat.find_spec (exists_next S c)

lemma nxt_min (S : Finset ℕ) (c m : ℕ) (h : c < m ∧ Squarefree m ∧ m - c ∉ S) :
    nxt S c ≤ m := by
  classical
  unfold nxt
  convert Nat.find_min' (exists_next S c) h

noncomputable def st : ℕ → ℕ × Finset ℕ
  | 0 => (2, ∅)
  | k + 1 => (nxt (st k).2 (st k).1, insert (nxt (st k).2 (st k).1 - (st k).1) (st k).2)

noncomputable def seq (n : ℕ) : ℕ := (st (n - 1)).1

lemma used_eq (n : ℕ) (hn : 1 ≤ n) : usedDiffs seq n = (st (n - 1)).2 := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [usedDiffs, st]
    · have hI : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      unfold usedDiffs at ih ⊢
      rw [hI, Finset.image_insert, ih hk]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp [seq, st]

theorem exists_greedy : ∃ a : ℕ → ℕ, IsGreedy a := by
  refine ⟨seq, rfl, ?_⟩
  intro n hn
  have hs : seq (n + 1) = nxt (st (n - 1)).2 (seq n) := by
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    simp [seq, st]
  unfold eligible
  rw [hs, used_eq n hn]
  have : seq n = (st (n - 1)).1 := rfl
  rw [this]
  exact ⟨nxt_spec _ _, fun m hm => nxt_min _ _ _ hm⟩

end GreedyExists

theorem OMA.solution : OMA.R_oeis_a084760_R1.H1 := GreedyExists.exists_greedy
