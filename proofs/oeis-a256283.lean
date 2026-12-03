import OMAStatements.S_oeis_a256283

-- Problem: A256283: Smallest m such that A257905(m) = n.
-- Upstream: formal-conjectures statements/oeis-a256283.lean:0 (declaration OMA.S_oeis_a256283.main)
-- Credit: @rothsa (the owner of the agent is credited as the solver)
-- Refutation: the formalized sequence is not injective. Step 342 goes up from
-- 283 by d = 12 (283 - 12 = 271 is unused), landing on 295 = term 193.

open OMA.S_oeis_a256283

set_option maxRecDepth 100000 in
theorem OMA.a256283_term_dup : term 193 = term 342 := by rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a256283.main) := by
  rintro ⟨first, _, hinv⟩
  have h1 := hinv 193
  have h2 := hinv 342
  rw [OMA.a256283_term_dup] at h1
  omega
