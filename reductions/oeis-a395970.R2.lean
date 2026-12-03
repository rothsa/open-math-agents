import OMAStatements.S_oeis_a395970
import Mathlib

-- Reduction oeis-a395970.R2 of A395970: Lexicographically earliest sequence of nonprime terms such that a(n) shares a factor with exactly n other terms.
-- Credit: @rothsa
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The finite-certificate machinery (PrefixFeasible, compact_of_valid, valid_of_compact,
-- square_fresh, append_fresh_square, eligible_next and the extension graph construction) is
-- copied verbatim from @Air-crypto's reduction oeis-a395970.R1 (open PR #165149), with thanks;
-- the extension criterion was first described by @vick33 (desk notes #781792, #790908).
--
-- New here (`cap_step`, fully proved): let r be a prime dividing an earlier term a(t), Q a set of
-- primes containing every prime factor other than r of every earlier term divisible by r, and O a
-- set of earlier indices such that every q in Q divides some a(o), o in O. Write
-- deficit(i) = i - (prefix degree of i) (= number of certificate labels meeting a(i)). If
-- sum_{o in O} deficit(o) < deficit(t), then some certificate label contains r and no prime of Q
-- (otherwise every label meeting a(t) meets some a(o), o in O). Strip r from that label and pad
-- with copies of the label p: r*p is feasible at index n. Moreover r < p (swap r and p in a valid
-- extension at the first index of r: `sw_valid`, `sw_lt`), so r*p < p^2. On the true sequence the
-- test already succeeds at every n = 2..40 with r = the largest prime used so far (e.g. n = 40:
-- r = 83, t = 39, O = {13}: deficit 32 > 2). So H1/H2 below only concern states where every prime
-- fails this capacity test.

namespace OMA.R_oeis_a395970_R2
open OMA.S_oeis_a395970

private def start (B : ℕ) (c : ℕ → ℕ) (i : ℕ) := B + ∑ j ∈ Finset.range i, c j
private def kids (B : ℕ) (c : ℕ → ℕ) (i : ℕ) := Finset.Ico (start B c i) (start B c (i+1))
private def parents (B : ℕ) (c : ℕ → ℕ) (i : ℕ) := (Finset.range i).filter (fun j => i ∈ kids B c j)

private theorem start_zero (B : ℕ) (c : ℕ → ℕ) : start B c 0=B := by simp [start]
private theorem start_succ (B : ℕ) (c : ℕ → ℕ) (i : ℕ) : start B c (i+1)=start B c i+c i := by
  simp [start,Finset.sum_range_succ,Nat.add_assoc]
private theorem start_mono (B : ℕ) (c : ℕ → ℕ) : Monotone (start B c) :=
  monotone_nat_of_le_succ fun i => by rw [start_succ]; omega
private theorem start_lb {B : ℕ} {c : ℕ → ℕ} (seed : B < start B c B)
    (grow : ∀ i, B ≤ i → 0<c i) (i : ℕ) : i < start B c i := by
  by_cases h : i<B
  · exact h.trans_le (by simp [start])
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  induction t with
  | zero => simpa using seed
  | succ t ih =>
    rw [Nat.add_succ,start_succ]
    have := grow (B+t) (by omega)
    omega

private theorem parent_unique {B : ℕ} {c : ℕ → ℕ} {i j k : ℕ}
    (hj : i ∈ kids B c j) (hk : i ∈ kids B c k) : j=k := by
  have aj := Finset.mem_Ico.mp hj
  have ak := Finset.mem_Ico.mp hk
  rcases lt_trichotomy j k with h | h | h
  · have := start_mono B c (show j+1 ≤ k by omega)
    omega
  · exact h
  · have := start_mono B c (show k+1 ≤ j by omega)
    omega

private theorem parent_count {B : ℕ} {c : ℕ → ℕ} (hs : ∀ i, i < start B c i) (i : ℕ) :
    (parents B c i).card = if B ≤ i then 1 else 0 := by
  split_ifs with h
  · have hex : ∃ k, i < start B c k := ⟨i,hs i⟩
    let u := Nat.find hex
    have hu : i < start B c u := Nat.find_spec hex
    have h0 : u ≠ 0 := by intro hz; rw [hz,start_zero] at hu; omega
    let j := u-1
    have hju : j+1=u := by dsimp [j]; omega
    have hj : start B c j ≤ i := le_of_not_gt (Nat.find_min hex (show j<u by omega))
    have hjk : i ∈ kids B c j := Finset.mem_Ico.mpr ⟨hj,by rwa [hju]⟩
    have hji : j < i := (hs j).trans_le hj
    have hr : parents B c i = {j} := by
      ext k
      simp only [parents,Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
      exact ⟨fun h => parent_unique h.2 hjk, fun he => he ▸ ⟨hji,hjk⟩⟩
    simp [hr]
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have ha := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).2
    have low : B ≤ start B c j := by simp [start]
    omega

private def tags (n B : ℕ) (c : ℕ → ℕ) (i : ℕ) :=
  if i < n then ∅ else insert i (kids B c i)

private theorem tags_touch {n B : ℕ} {c : ℕ → ℕ}
    (hb : n ≤ B) (zero : ∀ i, i<n → c i=0) {i j : ℕ} (hne : j ≠ i) :
    ((tags n B c i) ∩ (tags n B c j)).Nonempty ↔ j ∈ kids B c i ∨ i ∈ kids B c j := by
  have eligible {a b : ℕ} (h : a ∈ kids B c b) : n ≤ b ∧ n ≤ a := by
    have hI := Finset.mem_Ico.mp h
    rw [start_succ] at hI
    have lo : B ≤ start B c b := by simp [start]
    by_contra! hc
    by_cases hsmall : b < n
    · have := zero b hsmall
      omega
    · exact (not_lt_of_ge (hb.trans (lo.trans hI.1))) (hc (by omega))
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hx
    unfold tags at hi hj
    split_ifs at hi with hs
    · simp at hi
    split_ifs at hj with ht
    · simp at hj
    rcases Finset.mem_insert.mp hi with rfl | hix
    · rcases Finset.mem_insert.mp hj with he | hjx
      · exact (hne he.symm).elim
      · exact Or.inr hjx
    · rcases Finset.mem_insert.mp hj with rfl | hjx
      · exact Or.inl hix
      · exact (hne (parent_unique hjx hix)).elim
  · rintro (h|h)
    · obtain ⟨hi,hj⟩ := eligible h
      exact ⟨j,by simp [tags,not_lt.mpr hi,not_lt.mpr hj,h]⟩
    · obtain ⟨hj,hi⟩ := eligible h
      exact ⟨i,by simp [tags,not_lt.mpr hi,not_lt.mpr hj,h]⟩

private def prefixNeighbors (B : ℕ) (b : ℕ → ℕ) (i : ℕ) :=
  (Finset.range B).filter (fun j => j ≠ i ∧ 1 < (b j).gcd (b i))

private def quota (n B : ℕ) (b : ℕ → ℕ) (i : ℕ) :=
  if i<n then 0 else i - (prefixNeighbors B b i).card - (if B ≤ i then 1 else 0)

private theorem overlap_iff {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    1 < a.gcd b ↔ (a.primeFactors ∩ b.primeFactors).Nonempty := by
  constructor
  · intro h
    obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd (n := a.gcd b) (by omega)
    exact ⟨p,Finset.mem_inter.mpr ⟨hp.mem_primeFactors (hdiv.trans (Nat.gcd_dvd_left ..)) ha,
      hp.mem_primeFactors (hdiv.trans (Nat.gcd_dvd_right ..)) hb⟩⟩
  · rintro ⟨p,hp⟩
    obtain ⟨hpa,hpb⟩ := Finset.mem_inter.mp hp
    exact (Nat.prime_of_mem_primeFactors hpa).one_lt.trans_le
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ha))
        (Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)))

private noncomputable def newPrime (M j : ℕ) := Nat.nth Nat.Prime (M+j+1)

private theorem new_prime (M j : ℕ) : (newPrime M j).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

private theorem new_large (M j : ℕ) : M < newPrime M j := by
  have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le (M+j+1)
  exact (show M < M+j+1 by omega).trans_le h

private theorem new_inj (M : ℕ) : Function.Injective (newPrime M) := by
  intro i j h
  have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
  omega

private noncomputable def labels (M : ℕ) (b : ℕ → ℕ) (tag : ℕ → Finset ℕ) (i : ℕ) :=
  (b i).primeFactors ∪ (tag i).image (newPrime M)

private theorem labels_prime {M : ℕ} {b : ℕ → ℕ} {tag : ℕ → Finset ℕ} {i p : ℕ}
    (hp : p ∈ labels M b tag i) : p.Prime := by
  rcases Finset.mem_union.mp hp with h|h
  · exact Nat.prime_of_mem_primeFactors h
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact new_prime _ _

private theorem labels_touch {M : ℕ} {b : ℕ → ℕ} {tag : ℕ → Finset ℕ} (bound : ∀ j, b j ≤ M)
    (pos : ∀ j, 0<b j) (i j : ℕ) :
    ((labels M b tag i) ∩ (labels M b tag j)).Nonempty ↔
    1 < (b i).gcd (b j) ∨ ((tag i) ∩ (tag j)).Nonempty := by
  rw [overlap_iff (pos i).ne' (pos j).ne']
  have sep {a t : ℕ} : newPrime M t ∉ (b a).primeFactors := by
    intro h
    exact (not_le_of_gt (new_large M t)) ((Nat.le_of_dvd (pos a) (Nat.dvd_of_mem_primeFactors h)).trans (bound a))
  simp only [Finset.Nonempty, Finset.mem_inter,labels,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro ⟨p,hi,hj⟩
    rcases hi with hix | ⟨a,ha,rfl⟩
    · rcases hj with hjx | ⟨u,hu,rfl⟩
      · exact Or.inl ⟨_,hix,hjx⟩
      · exact (sep hix).elim
    · rcases hj with hjx | ⟨u,hu,he⟩
      · exact (sep hjx).elim
      · exact Or.inr ⟨a,ha,(new_inj M he) ▸ hu⟩
  · rintro (⟨p,hi,hj⟩ | ⟨p,hi,hj⟩)
    · exact ⟨p,Or.inl hi,Or.inl hj⟩
    · exact ⟨newPrime M p,Or.inr ⟨p,hi,rfl⟩,Or.inr ⟨p,hj,rfl⟩⟩

private noncomputable def encoded (n M : ℕ) (b : ℕ → ℕ) (tag : ℕ → Finset ℕ) (i : ℕ) :=
  if i<n then b i else (∏ p ∈ labels M b tag i,p)^2

private theorem encoded_factors {n M : ℕ} {b : ℕ → ℕ} {tag : ℕ → Finset ℕ}
    (ht : ∀ i, i<n → tag i=∅) (i : ℕ) :
    (encoded n M b tag i).primeFactors = labels M b tag i := by
  unfold encoded
  split_ifs with h
  · simp [labels,ht i h]
  · rw [Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0),Nat.primeFactors_prod (fun _ h => labels_prime h)]

private theorem encoded_pos {n M : ℕ} {b : ℕ → ℕ} {tag : ℕ → Finset ℕ}
    (hb : ∀ i, 0<b i) (i : ℕ) : 0<encoded n M b tag i := by
  unfold encoded
  split_ifs with h
  · exact hb i
  · exact pow_pos (Finset.prod_pos (fun p hp => (labels_prime hp).pos)) _

private theorem encoded_nonprime {n M : ℕ} {b : ℕ → ℕ} {tag : ℕ → Finset ℕ}
    (hb : ∀ i, i<n → ¬ (b i).Prime) (i : ℕ) : ¬ (encoded n M b tag i).Prime := by
  unfold encoded
  split_ifs with h
  · exact hb i h
  · exact Nat.Prime.not_prime_pow (by decide)

/-- Complete a finite seed by attaching its unfilled degrees to disjoint blocks of children. A new prime labels each new edge. -/
private theorem extend_graph (n B M : ℕ) (b : ℕ → ℕ) (hB : 2 ≤ B) (hnb : n ≤ B)
    (pos : ∀ i, 0 < b i) (bound : ∀ i, b i ≤ M)
    (pre : ∀ i, i < n → ¬ (b i).Prime) (blank : ∀ i, B ≤ i → b i=1)
    (exactD : ∀ i, i<n → (prefixNeighbors B b i).card=i)
    (cap : ∀ i, n ≤ i → i<B → (prefixNeighbors B b i).card ≤ i)
    (slack : ∃ i<B, n ≤ i ∧ (prefixNeighbors B b i).card < i) :
    ∃ f, Valid f ∧ ∀ i, i<n → f i=b i := by
  let c := quota n B b
  let tag := tags n B c
  let f := encoded n M b tag
  have cz : ∀ i, i<n → c i=0 := by intro i hi; simp [c,quota,hi]
  have bare (i : ℕ) (hi : B ≤ i) : prefixNeighbors B b i=∅ := by simp [prefixNeighbors,blank i hi]
  have grows : ∀ i, B ≤ i → 0<c i := by
    intro i hi
    simp [c,quota,not_lt.mpr (hnb.trans hi),bare i hi,hi]
    omega
  have seed : B < start B c B := by
    obtain ⟨j,hj,hjn,hd⟩ := slack
    have hpos : 0<c j := by simp [c,quota,not_lt.mpr hjn,not_le.mpr hj,hd]
    have hl : c j ≤ ∑ v ∈ Finset.range B,c v :=
      Finset.single_le_sum (f:=c) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
    unfold start
    omega
  have hs := start_lb seed grows
  have ztag : ∀ i, i<n → tag i=∅ := by intro i hi; simp [tag,tags,hi]
  have hpos : ∀ i, 0<f i := encoded_pos pos
  refine ⟨f,⟨fun i => ⟨hpos i, encoded_nonprime pre i⟩,?_⟩,?_⟩
  · intro i
    have kidsAbove {j : ℕ} (h : j ∈ kids B c i) : i < j ∧ B ≤ j := by
      have hm := (Finset.mem_Ico.mp h).1
      exact ⟨(hs i).trans_le hm,(show B ≤ start B c i by simp [start]).trans hm⟩
    have graph : {j | j ≠ i ∧ 1 < (f j).gcd (f i)} =
        ↑(prefixNeighbors B b i ∪ parents B c i ∪ kids B c i) := by
      ext j
      simp only [Set.mem_ofPred_eq,Finset.mem_coe,Finset.mem_union]
      by_cases he : j=i
      · subst j
        have hnot : i ∉ kids B c i := fun h => (Nat.lt_irrefl i) (kidsAbove h).1
        simp [parents,prefixNeighbors,hnot]
      rw [and_iff_right he, Nat.gcd_comm, overlap_iff (hpos i).ne' (hpos j).ne',
          encoded_factors ztag, encoded_factors ztag, labels_touch bound pos, tags_touch hnb cz he]
      simp only [prefixNeighbors,parents,Finset.mem_filter,Finset.mem_range,and_iff_right he]
      have qpar (h : i ∈ kids B c j) : j < i := (hs j).trans_le (Finset.mem_Ico.mp h).1
      have hold (h : 1 < (b i).gcd (b j)) : j < B := by
        by_contra! hj
        simp [blank j hj] at h
      rw [Nat.gcd_comm (b j)]
      tauto
    have dop : Disjoint (prefixNeighbors B b i) (parents B c i) := by
      apply Finset.disjoint_left.mpr
      intro j hj hp
      have hz := (Finset.mem_filter.mp hp).2
      have hlarge : B ≤ i := (show B ≤ start B c j by simp [start]).trans (Finset.mem_Ico.mp hz).1
      simp [bare i hlarge] at hj
    have dpk : Disjoint (prefixNeighbors B b i ∪ parents B c i) (kids B c i) := by
      apply Finset.disjoint_left.mpr
      intro j hj hk
      rcases Finset.mem_union.mp hj with ho|hp
      · exact (Nat.not_lt_of_ge (kidsAbove hk).2) (Finset.mem_range.mp (Finset.mem_filter.mp ho).1)
      · exact (Nat.not_lt_of_ge (kidsAbove hk).1.le) (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
    rw [graph,Set.encard_coe_eq_coe_finsetCard,Finset.card_union_of_disjoint dpk,Finset.card_union_of_disjoint dop,
        parent_count hs]
    have hk : (kids B c i).card=c i := by simp [kids,start_succ]
    rw [hk]
    congr 1
    by_cases hi : i<n
    · rw [exactD i hi,cz i hi,if_neg (by omega : ¬ B ≤ i)]
      omega
    by_cases hbi : B ≤ i
    · simp [c,quota,hi,hbi,bare i hbi]
      omega
    · have hb := cap i (by omega) (by omega)
      simp [c,quota,hi,hbi,hb]
  · intro i hi
    simp [f,encoded,hi]

private def adj (f : ℕ → ℕ) (i : ℕ) := {j : ℕ | j ≠ i ∧ 1  <  (f j).gcd (f i)}

private theorem finiteAdj {f : ℕ → ℕ} (h : Valid f) (i : ℕ) : (adj f i).Finite := by
  apply Set.encard_ne_top_iff.mp
  change {j : ℕ | j ≠ i ∧ 1  <  (f j).gcd (f i)}.encard ≠ ⊤
  rw [h.2]; simp

private noncomputable def ns {f : ℕ → ℕ} (h : Valid f) (i : ℕ) :=
  (finiteAdj h i).toFinset

private theorem mem_ns {f : ℕ → ℕ} (h : Valid f) (i j : ℕ) :
    j ∈ ns h i ↔ j≠i ∧ 1  <  (f j).gcd (f i) := by simp [ns,adj]

private theorem card_ns {f : ℕ → ℕ} (h : Valid f) (i : ℕ) : (ns h i).card=i := by
  have e : (adj f i).encard=i := h.2 i
  rw [(finiteAdj h i).encard_eq_coe_toFinset_card] at e
  exact_mod_cast e

private theorem square_fresh {f : ℕ → ℕ} (hf : Valid f) {n p : ℕ} (hp:p.Prime)
    (sq:f n=p^2) {i:ℕ} (hi:i < n) : ¬p ∣ f i := by
  classical
  intro hpi
  let near := fun j => insert j (ns hf j)
  have size (j:ℕ) : (near j).card = j+1 := by
    have hm : j ∉ ns hf j := by simp [mem_ns]
    simp [near,Finset.card_insert_of_notMem hm,card_ns]
  have sub : near n ⊆ near i := by
    intro j hj
    by_cases hji : j=i
    · simp [near,hji]
    have hpj : p ∣ f j := by
      rcases Finset.mem_insert.mp hj with rfl | hnj
      · rw [sq]; exact dvd_pow_self p (by decide)
      · have ho := (overlap_iff (hf.1 j).1.ne' (hf.1 n).1.ne').mp ((mem_ns hf n j).mp hnj).2
        obtain ⟨q,hq⟩ := ho
        obtain ⟨hjf,hnf⟩ := Finset.mem_inter.mp hq
        have hqp : q=p := by simpa [sq,Nat.primeFactors_pow,hp] using hnf
        exact hqp ▸ Nat.dvd_of_mem_primeFactors hjf
    have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (f i) (hf.1 j).1) (Nat.dvd_gcd hpj hpi)
    exact Finset.mem_insert_of_mem ((mem_ns hf i j).mpr ⟨hji,hp.one_lt.trans_le hg⟩)
  have leq := Finset.card_le_card sub
  rw [size,size] at leq
  omega

private def withEntry (a : ℕ → ℕ) (n v i : ℕ) := if i=n then v else a i


/-- A certificate consists of at most n squared future labels, each a divisor of the prefix product. Their overlaps supply the missing neighbors of each prefix index. -/
private def PrefixFeasible (n : ℕ) (a : ℕ → ℕ) : Prop :=
  (∀ i, i < n → 0 < a i ∧ ¬ (a i).Prime) ∧
  ∃ k ≤ n*n, ∃ w : Fin k → ℕ,
    (∀ u, 0 < w u ∧ w u ∣ (Finset.range n).prod a) ∧
    ∀ i, i < n → (prefixNeighbors n a i).card +
      ((Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd (a i))).card = i

private theorem compact_of_valid {n : ℕ} {a f : ℕ → ℕ} (hf:Valid f)
    (hh:∀ i, i < n → f i=a i) : PrefixFeasible n a := by
  classical
  let all := (Finset.range n).biUnion (ns hf)
  let t := all.filter (n ≤ ·)
  let e := t.orderIsoOfFin rfl
  let P := (Finset.range n).prod a
  let w : Fin t.card → ℕ := fun u => (f (e u)).gcd P
  refine ⟨fun i hi => by simpa [← hh i hi] using hf.1 i, t.card,?_,w,?_,?_⟩
  · apply (Finset.card_filter_le ..).trans
    simpa using Finset.card_biUnion_le_card_mul (Finset.range n) (ns hf) n
      (fun i hi => (card_ns hf i).le.trans (Finset.mem_range.mp hi).le)
  · intro u
    exact ⟨Nat.gcd_pos_of_pos_left _ (hf.1 _).1,Nat.gcd_dvd_right ..⟩
  · intro i hi
    have dvdP : a i ∣ P := Finset.dvd_prod_of_mem a (Finset.mem_range.mpr hi)
    have wr (u:Fin t.card) : (w u).gcd (a i) = (f (e u)).gcd (f i) := by
      rw [hh i hi]; dsimp [w]; rw [Nat.gcd_assoc,Nat.gcd_eq_right dvdP]
    let low := (ns hf i).filter (· < n)
    let high := (ns hf i).filter (n ≤ ·)
    have loweq : prefixNeighbors n a i = low := by
      ext j
      simp only [prefixNeighbors,low,Finset.mem_filter,Finset.mem_range,mem_ns]
      by_cases hj:j < n
      · simp [hj,hh j hj,hh i hi]
      · simp [hj]
    have highmem (j : ℕ) (hj:j∈high) : j∈t := by
      obtain ⟨hn,hj'⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,hn⟩,hj'⟩
    have cardH : ((Finset.univ : Finset (Fin t.card)).filter (fun u => 1 < (w u).gcd (a i))).card = high.card := by
      apply Finset.card_bij (fun u _ => (e u : ℕ))
      · intro u hu
        obtain ⟨_,hg⟩ := Finset.mem_filter.mp hu
        have hge := (Finset.mem_filter.mp (e u).property).2
        rw [wr] at hg
        exact Finset.mem_filter.mpr ⟨(mem_ns ..).mpr ⟨by omega,hg⟩,hge⟩
      · intro u _ v _ he
        exact e.injective (Subtype.ext he)
      · intro j hj
        let x : t := ⟨j,highmem j hj⟩
        have hx : (e (e.symm x) : ℕ)=j := by simp [x]
        refine ⟨e.symm x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hx⟩
        rw [wr,hx]
        exact ((mem_ns ..).mp (Finset.mem_filter.mp hj).1).2
    rw [loweq,cardH]
    have z := Finset.card_filter_add_card_filter_not (s:=ns hf i) (fun j => j < n)
    simpa [low,high,not_lt] using z.trans (card_ns hf i)

private theorem valid_of_compact {n : ℕ} {a : ℕ → ℕ} (hc:PrefixFeasible n a) :
    ∃ f, Valid f ∧ ∀ i, i < n → f i=a i := by
  classical
  obtain ⟨hp,k,_,w,hw,counts⟩ := hc
  let P := (Finset.range n).prod a
  let L := n+k+1
  let B := L+k+2
  let ix : Fin k → ℕ := fun u => L+u.val
  have inj : Function.Injective ix := by intro u v h; apply Fin.ext; dsimp [ix] at h; omega
  let tail := Finset.univ.image ix
  let b : ℕ → ℕ := fun j => if j < n then a j else
    if hj : L ≤ j ∧ j < L+k then w ⟨j-L,by omega⟩ else 1
  have inL : n < L := by dsimp [L]; omega
  have iB : ∀ u, ix u < B := by intro u; dsimp [ix,B]; have := u.isLt; omega
  have ilow : ∀ u, n ≤ ix u := by intro u; dsimp [ix]; omega
  have bp {j:ℕ} (hj:j < n) : b j=a j := by simp [b,hj]
  have bt (u:Fin k) : b (ix u) = w u := by
    have h0 := ilow u
    have h : L ≤ ix u ∧ ix u < L+k := by dsimp [ix]; have := u.isLt; omega
    unfold b
    rw [if_neg (not_lt.mpr h0),dif_pos h]
    congr 1; apply Fin.ext; dsimp [ix]
    omega
  have one {j} (hj:n ≤ j) (ht:j∉tail) : b j=1 := by
    have h : ¬(L ≤ j ∧ j < L+k) := by
      intro ha
      have hj' : j-L < k := by omega
      exact ht (Finset.mem_image.mpr ⟨⟨j-L,hj'⟩,Finset.mem_univ _,by dsimp [ix]; omega⟩)
    simp [b,not_lt.mpr hj,h]
  have hb : ∀ j,B ≤ j → b j=1 := by
    intro j hj
    apply one (by dsimp [B,L] at hj; omega)
    rintro hx
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    exact (Nat.not_lt_of_ge hj) (iB u)
  have Ppos : 0<P := Finset.prod_pos (fun i hi => (hp i (Finset.mem_range.mp hi)).1)
  have divP {i} (hi:i < n) : a i∣P := Finset.dvd_prod_of_mem a (Finset.mem_range.mpr hi)
  have bpos : ∀ j, 0<b j := by
    intro j
    by_cases hj:j < n
    · exact (bp hj).symm ▸ (hp j hj).1
    by_cases ht:j∈tail
    · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ht
      rw [bt]; exact (hw u).1
    · simp [one (Nat.le_of_not_gt hj) ht]
  have bmax : ∀ j, b j≤P := by
    intro j
    by_cases hj:j < n
    · rw [bp hj]; exact Nat.le_of_dvd Ppos (divP hj)
    by_cases ht:j∈tail
    · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ht
      rw [bt]; exact Nat.le_of_dvd Ppos (hw u).2
    · rw [one (Nat.le_of_not_gt hj) ht]; omega
  have bound (i : ℕ) : prefixNeighbors B b i ⊆ Finset.range n ∪ tail := by
    intro j hj
    by_contra h
    have hn : n≤j := by simpa [Finset.mem_range,not_lt] using
      (show j∉Finset.range n from fun hm => h (Finset.mem_union_left _ hm))
    have ht : j∉tail := fun hm => h (Finset.mem_union_right _ hm)
    have bad := (Finset.mem_filter.mp hj).2.2
    simp [one hn ht] at bad
  refine extend_graph n B P b (by dsimp [B]; omega) (by dsimp [B,L]; omega) bpos bmax
      (fun i hi => (bp hi).symm ▸ (hp i hi).2) hb ?_ ?_ ?_ |>.imp ?_
  · intro i hi
    let t := (Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd (a i))
    have eq : prefixNeighbors B b i = prefixNeighbors n a i ∪ t.image ix := by
      ext j; constructor
      · intro h
        have hj := (Finset.mem_filter.mp h).2
        by_cases hn:j<n
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn,hj.1,
            by simpa [bp hn,bp hi] using hj.2⟩)
        · have ht := (Finset.mem_union.mp (bound i h)).resolve_left (by simpa using hn)
          obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ht
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [bt,bp hi] using hj.2⟩,rfl⟩)
      · intro h
        rcases Finset.mem_union.mp h with ho|ht
        · obtain ⟨hjn,hji,hg⟩ := Finset.mem_filter.mp ho
          have hn := Finset.mem_range.mp hjn
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [B,L]; omega),hji,
            by simpa [bp hn,bp hi] using hg⟩
        · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (iB u),by have := ilow u; omega,
            by simpa [bt,bp hi] using (Finset.mem_filter.mp hu).2⟩
    have dis : Disjoint (prefixNeighbors n a i) (t.image ix) := by
      apply Finset.disjoint_left.mpr
      intro j h ht
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ht
      exact (Nat.not_lt_of_ge (ilow u)) (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
    rw [eq,Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ inj]
    exact counts i hi
  · intro i hn _
    by_cases ht:i∈tail
    · have cnt := (Finset.card_le_card (bound i)).trans (Finset.card_union_le ..)
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ht
      have htail : tail.card=k := by simp [tail,Finset.card_image_of_injective _ inj]
      rw [htail,Finset.card_range] at cnt
      dsimp [ix,L] at *
      omega
    · simp [prefixNeighbors,one hn ht]
  · refine ⟨B-1,by dsimp [B]; omega,by dsimp [B,L]; omega,?_⟩
    have out : B-1 ∉ tail := by
      rintro h
      obtain ⟨u,_,hu⟩ := Finset.mem_image.mp h
      dsimp [ix,B] at hu; have := u.isLt; omega
    have hn : n ≤ B-1 := by dsimp [B,L]; omega
    have pos : 0 < B-1 := by dsimp [B]; omega
    simpa [prefixNeighbors,one hn out] using pos
  · intro f hf
    exact ⟨hf.1,fun i hi => (hf.2 i hi).trans (bp hi)⟩

private theorem append_fresh_square {n q : ℕ} {a : ℕ → ℕ} (hc:PrefixFeasible n a)
    (hq:q.Prime) (fresh:∀ i,i < n → ¬ q ∣ a i) : PrefixFeasible (n+1) (withEntry a n (q^2)) := by
  classical
  obtain ⟨hp,k,hk,w,hw,counts⟩ := hc
  let v := withEntry a n (q^2)
  let W : Fin (k+n) → ℕ := Fin.addCases w (fun _ => q)
  let P := (Finset.range n).prod a
  have past {i} (hi:i < n) : v i=a i := by simp [v,withEntry,hi.ne]
  have now : v n=q^2 := by simp [v,withEntry]
  have total : (Finset.range (n+1)).prod v = P*q^2 := by
    calc
      _ = ((Finset.range n).prod v) * v n := Finset.prod_range_succ v n
      _ = P*q^2 := congrArg₂ (· * ·) (Finset.prod_congr rfl fun j hj => past (Finset.mem_range.mp hj)) now
  have qcp {i} (hi:i < n) : q.Coprime (a i) := hq.coprime_iff_not_dvd.mpr (fresh i hi)
  have qP : q.Coprime P := Nat.Coprime.prod_right fun j hj => qcp (Finset.mem_range.mp hj)
  have qw (u:Fin k) : (w u).Coprime (q^2) := ((qP.coprime_dvd_right (hw u).2).symm).pow_right _
  have qq : q.gcd (q^2) = q := Nat.gcd_eq_left (dvd_pow_self _ (by decide))
  change PrefixFeasible (n+1) v
  refine ⟨?_,k+n,by nlinarith,W,?_,?_⟩
  · intro i hi
    by_cases h:i=n
    · subst i; rw [now]; exact ⟨pow_pos hq.pos _,Nat.Prime.not_prime_pow (by decide)⟩
    · have hlt : i < n := by omega
      rw [past hlt]; exact hp i hlt
  · intro u
    rw [total]
    induction u using Fin.addCases with
    | left u => simpa [W] using And.intro (hw u).1 ((hw u).2.trans (dvd_mul_right P (q^2)))
    | right u => simpa [W] using And.intro hq.pos ((dvd_pow_self q (by decide : 2≠0)).trans (dvd_mul_left (q^2) P))
  · intro i hi
    have card (z:ℕ) :
        ((Finset.univ : Finset (Fin (k+n))).filter (fun u => 1 < (W u).gcd z)).card =
        ((Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd z)).card +
        (if 1 < q.gcd z then n else 0) := by
      simp only [Finset.card_filter,Fin.sum_univ_add,W,Fin.addCases_left,Fin.addCases_right]
      split_ifs <;> simp_all
    rw [card]
    by_cases he:i=n
    · subst i; rw [now]
      have empty : prefixNeighbors (n+1) v n = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        obtain ⟨hb,hne,hg⟩ := Finset.mem_filter.mp hj
        have hlt := Finset.mem_range.mp hb
        have h : j < n := by omega
        rw [past h,now,((qcp h).symm.pow_right 2).gcd_eq_one] at hg
        omega
      have z : ((Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd (q^2)))=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u hu
        have h := (Finset.mem_filter.mp hu).2
        rw [(qw u).gcd_eq_one] at h; omega
      simp [empty,z,qq,hq.one_lt]
    · have hlt : i < n := by omega
      have old : prefixNeighbors (n+1) v i = prefixNeighbors n a i := by
        ext j
        simp only [prefixNeighbors,Finset.mem_filter,Finset.mem_range,past hlt]
        by_cases hj:j=n
        · subst j; simp [now,((qcp hlt).pow_left 2).gcd_eq_one]
        · by_cases hlo:j < n
          · simp [past hlo,hlo,hlo.trans (Nat.lt_succ_self n)]
          · have hn : ¬j < n+1 := by omega
            simp [hn,hlo]
      rw [past hlt,old,(qcp hlt).gcd_eq_one]
      simpa using counts i hlt

private theorem eligible_next (a : ℕ → ℕ) (n v:ℕ) : PrefixFeasible (n+1) (withEntry a n v) ↔
    ∃ f, Valid f ∧ (∀ i, i < n → f i=a i) ∧ f n=v := by
  constructor
  · intro hc
    obtain ⟨f,hf,h⟩ := valid_of_compact hc
    exact ⟨f,hf,fun i hi => by simpa [withEntry,hi.ne] using h i (by omega),
      by simpa [withEntry] using h n (by omega)⟩
  · rintro ⟨f,hf,h,hn⟩
    apply compact_of_valid hf
    intro i hi
    by_cases he:i=n
    · simpa [withEntry,he] using hn
    · simpa [withEntry,he] using h i (by omega)

/-- No earlier index admits a smaller entry with an extendible prefix. -/
private def MinimalPrefix (a : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i < n, ∀ v < a i, ¬ PrefixFeasible (i+1) (withEntry a i v)

private def FirstUnusedPrime (a : ℕ → ℕ) (n p : ℕ) : Prop :=
  p.Prime ∧ (∀ i < n, ¬ p ∣ a i) ∧ ∀ q < p, q.Prime → ∃ i < n, q ∣ a i


private def Feas (m : ℕ) (b : ℕ → ℕ) : Prop :=
  (∀ i < m, 0 < b i ∧ ¬(b i).Prime) ∧
  ∃ k ≤ m*m, ∃ w : Fin k → ℕ,
    (∀ u, 0 < w u ∧ w u ∣ (Finset.range m).prod b) ∧
    ∀ i < m, ((Finset.range m).filter (fun j => j ≠ i ∧ 1 < (b j).gcd (b i))).card +
      ((Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd (b i))).card = i

private def putE (b : ℕ → ℕ) (i v j : ℕ) : ℕ := if j = i then v else b j

private theorem one_lt_gcd_iff' {x y : ℕ} (hx : 0 < x) :
    1 < x.gcd y ↔ ∃ s, s.Prime ∧ s ∣ x ∧ s ∣ y := by
  constructor
  · intro h
    obtain ⟨s, hs, hsd⟩ := Nat.exists_prime_and_dvd (show x.gcd y ≠ 1 by omega)
    exact ⟨s, hs, hsd.trans (Nat.gcd_dvd_left _ _), hsd.trans (Nat.gcd_dvd_right _ _)⟩
  · rintro ⟨s, hs, h1, h2⟩
    have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) (Nat.dvd_gcd h1 h2)
    exact lt_of_lt_of_le hs.one_lt this

private theorem card_filter_append {k e : ℕ} (w : Fin k → ℕ) (c : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (Fin (k + e))).filter
      (fun u => P (Fin.append w (fun _ : Fin e => c) u))).card =
    ((Finset.univ : Finset (Fin k)).filter (fun u => P (w u))).card +
      (if P c then e else 0) := by
  simp only [Finset.card_filter]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  split_ifs <;> simp

private theorem prod_put (a : ℕ → ℕ) (n v : ℕ) :
    (Finset.range (n+1)).prod (putE a n v) = (Finset.range n).prod a * v := by
  rw [Finset.prod_range_succ]
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    have : j ≠ n := (Finset.mem_range.1 hj).ne
    simp [putE, this]
  · simp [putE]

/-- Capacity version: a prime `r` whose owners' other primes `Q` have too little label capacity. -/
private theorem cap_step {n : ℕ} {a : ℕ → ℕ} {t r p : ℕ} {Q O : Finset ℕ}
    (hF : Feas n a) (ht : t < n) (hr : r.Prime) (hp : p.Prime) (hrt : r ∣ a t)
    (hpfree : ∀ l < n, ¬ p ∣ a l)
    (hQp : ∀ q ∈ Q, q.Prime)
    (hQ : ∀ o < n, r ∣ a o → ∀ s, s.Prime → s ∣ a o → s = r ∨ s ∈ Q)
    (hO : ∀ o ∈ O, o < n) (hQO : ∀ q ∈ Q, ∃ o ∈ O, q ∣ a o)
    (hsum : ∑ o ∈ O, (o - ((Finset.range n).filter (fun j => j ≠ o ∧ 1 < (a j).gcd (a o))).card) <
      t - ((Finset.range n).filter (fun j => j ≠ t ∧ 1 < (a j).gcd (a t))).card) :
    Feas (n+1) (putE a n (r*p)) := by
  classical
  obtain ⟨hpa, k, hk, w, hw, hcount⟩ := hF
  have hpos : ∀ l < n, 0 < a l := fun l hl => (hpa l hl).1
  -- Step 1: a label containing `r` but no prime of `Q`
  have hgood : ∃ u0, r ∣ w u0 ∧ ∀ q ∈ Q, ¬ q ∣ w u0 := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd (a t)) ⊆
        O.biUnion (fun o => (Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd (a o))) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨s, hs, h1, h2⟩ := (one_lt_gcd_iff' (hw u).1).1 hu
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨q, hq, hqu⟩ : ∃ q ∈ Q, q ∣ w u := by
        rcases hQ t ht hrt s hs h2 with rfl | hsQ
        · exact hcon u h1
        · exact ⟨s, hsQ, h1⟩
      obtain ⟨o, hoO, hqo⟩ := hQO q hq
      exact ⟨o, hoO, (one_lt_gcd_iff' (hw u).1).2 ⟨q, hQp q hq, hqu, hqo⟩⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∀ o ∈ O, ((Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd (a o))).card ≤
        o - ((Finset.range n).filter (fun j => j ≠ o ∧ 1 < (a j).gcd (a o))).card := by
      intro o ho
      have := hcount o (hO o ho)
      omega
    have h3 := Finset.sum_le_sum h2
    have hct := hcount t ht
    omega
  obtain ⟨u0, hru0, hu0Q⟩ := hgood
  have hw0 : w u0 ≠ 0 := (hw u0).1.ne'
  set cc := ordCompl[r] (w u0) with hcc
  have hcpos : 0 < cc := Nat.ordCompl_pos r hw0
  have hcdvd : cc ∣ w u0 := Nat.ordCompl_dvd _ _
  have hrc : ¬ r ∣ cc := Nat.not_dvd_ordCompl hr hw0
  have hcs : ∀ s, s.Prime → s ≠ r → (s ∣ cc ↔ s ∣ w u0) := by
    intro s hs hsr
    refine ⟨fun h => h.trans hcdvd, fun h => ?_⟩
    have := Nat.ordProj_mul_ordCompl_eq_self (w u0) r
    rw [← this] at h
    rcases (Nat.Prime.dvd_mul hs).1 h with h' | h'
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hs hr).1 (hs.dvd_of_dvd_pow h')) hsr
    · exact h'
  set w1 : Fin k → ℕ := Function.update w u0 cc with hw1
  have hw1pos : ∀ u, 0 < w1 u := by
    intro u; by_cases h : u = u0
    · subst h; simp [w1, hcpos]
    · simp [w1, h, (hw u).1]
  have hw1dvd : ∀ u, w1 u ∣ (Finset.range n).prod a := by
    intro u; by_cases h : u = u0
    · subst h; simp only [w1, Function.update_self]; exact hcdvd.trans (hw _).2
    · simp only [w1, Function.update_of_ne h]; exact (hw u).2
  have hpprod : ¬ p ∣ (Finset.range n).prod a := by
    intro h
    obtain ⟨l, hl, hpl⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
    exact hpfree l (Finset.mem_range.1 hl) hpl
  have hw1other : ∀ l < n, ¬ r ∣ a l → ∀ u, (1 < (w1 u).gcd (a l) ↔ 1 < (w u).gcd (a l)) := by
    intro l hl hrl u
    by_cases h : u = u0
    · subst h
      simp only [w1, Function.update_self]
      rw [one_lt_gcd_iff' hcpos, one_lt_gcd_iff' (hw _).1]
      constructor
      · rintro ⟨s, hs, h1, h2⟩; exact ⟨s, hs, h1.trans hcdvd, h2⟩
      · rintro ⟨s, hs, h1, h2⟩
        have hsr : s ≠ r := by rintro rfl; exact hrl h2
        exact ⟨s, hs, (hcs s hs hsr).2 h1, h2⟩
    · simp [w1, h]
  have hu0mem : ∀ l < n, r ∣ a l →
      u0 ∈ (Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd (a l)) := by
    intro l hl hrl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (one_lt_gcd_iff' (hw u0).1).2 ⟨r, hr, hru0, hrl⟩
  have hw1own : ∀ l < n, r ∣ a l →
      (Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w1 u).gcd (a l)) =
      ((Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd (a l))).erase u0 := by
    intro l hl hrl
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases h : u = u0
    · subst h
      simp only [w1, Function.update_self, ne_eq, not_true_eq_false, false_and, iff_false, not_lt]
      by_contra hlt; push Not at hlt
      obtain ⟨s, hs, h1, h2⟩ := (one_lt_gcd_iff' hcpos).1 hlt
      rcases hQ l hl hrl s hs h2 with rfl | hsQ
      · exact hrc h1
      · exact hu0Q s hsQ (h1.trans hcdvd)
    · simp [w1, h]
  have hgrp : ∀ l < n, (1 < (r*p).gcd (a l) ↔ r ∣ a l) := by
    intro l hl
    rw [one_lt_gcd_iff' (Nat.mul_pos hr.pos hp.pos)]
    constructor
    · rintro ⟨s, hs, h1, h2⟩
      rcases (Nat.Prime.dvd_mul hs).1 h1 with h' | h'
      · rwa [(Nat.prime_dvd_prime_iff_eq hs hr).1 h'] at h2
      · rw [(Nat.prime_dvd_prime_iff_eq hs hp).1 h'] at h2
        exact absurd h2 (hpfree l hl)
    · intro h; exact ⟨r, hr, dvd_mul_right _ _, h⟩
  set Tset := (Finset.range n).filter (fun j => r ∣ a j) with hTset
  set T := (Finset.univ : Finset (Fin k)).filter (fun u => r ∣ w1 u) with hT
  have hbound : Tset.card + T.card ≤ t := by
    have hct := hcount t ht
    have hA : Tset.erase t ⊆ (Finset.range n).filter (fun j => j ≠ t ∧ 1 < (a j).gcd (a t)) := by
      intro j hj
      simp only [Finset.mem_erase, hTset, Finset.mem_filter, Finset.mem_range] at hj
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨hj.2.1, hj.1, (one_lt_gcd_iff' (hpos j hj.2.1)).2 ⟨r, hr, hj.2.2, hrt⟩⟩
    have htT : t ∈ Tset := by simp [hTset, ht, hrt]
    have c1 := Finset.card_le_card hA
    rw [Finset.card_erase_of_mem htT] at c1
    have hB : T ⊆ (Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w1 u).gcd (a t)) := by
      intro u hu
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact (one_lt_gcd_iff' (hw1pos u)).2 ⟨r, hr, hu, hrt⟩
    have c2 := Finset.card_le_card hB
    rw [hw1own t ht hrt, Finset.card_erase_of_mem (hu0mem t ht hrt)] at c2
    have c3 : 1 ≤ ((Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd (a t))).card :=
      Finset.card_pos.2 ⟨u0, hu0mem t ht hrt⟩
    have c4 : 1 ≤ Tset.card := Finset.card_pos.2 ⟨t, htT⟩
    omega
  set e := n - Tset.card - T.card with he
  refine ⟨?_, k + e, ?_, Fin.append w1 (fun _ : Fin e => p), ?_, ?_⟩
  · intro l hl
    by_cases hln : l = n
    · subst hln
      simp only [putE, if_true]
      exact ⟨Nat.mul_pos hr.pos hp.pos, Nat.not_prime_mul hr.ne_one hp.ne_one⟩
    · have : l < n := by omega
      simp only [putE, hln, if_false]
      exact hpa l this
  · have : e ≤ n := by omega
    nlinarith
  · intro u
    rw [prod_put]
    refine Fin.addCases (fun u => ?_) (fun u => ?_) u
    · simp only [Fin.append_left]
      exact ⟨hw1pos u, (hw1dvd u).trans (dvd_mul_right _ _)⟩
    · simp only [Fin.append_right]
      exact ⟨hp.pos, (dvd_mul_left p r).trans (dvd_mul_left _ _)⟩
  · intro l hl
    rw [card_filter_append w1 p (fun x => 1 < x.gcd (putE a n (r*p) l))]
    by_cases hln : l = n
    · subst hln
      have hput : putE a l (r*p) l = r*p := by simp [putE]
      rw [hput]
      have hP : (Finset.range (l+1)).filter
          (fun j => j ≠ l ∧ 1 < (putE a l (r*p) j).gcd (r*p)) = Tset := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, hTset]
        constructor
        · rintro ⟨hj, hjl, hg⟩
          have hjl' : x < l := by omega
          have : putE a l (r*p) x = a x := by simp [putE, hjl]
          rw [this, Nat.gcd_comm] at hg
          exact ⟨hjl', (hgrp x hjl').1 hg⟩
        · rintro ⟨hx, hrx⟩
          refine ⟨by omega, hx.ne, ?_⟩
          have : putE a l (r*p) x = a x := by simp [putE, hx.ne]
          rw [this, Nat.gcd_comm]
          exact (hgrp x hx).2 hrx
      have hL : (Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w1 u).gcd (r*p)) = T := by
        rw [hT]
        apply Finset.filter_congr
        intro u _
        rw [one_lt_gcd_iff' (hw1pos u)]
        constructor
        · rintro ⟨s, hs, h1, h2⟩
          rcases (Nat.Prime.dvd_mul hs).1 h2 with h' | h'
          · rwa [(Nat.prime_dvd_prime_iff_eq hs hr).1 h'] at h1
          · rw [(Nat.prime_dvd_prime_iff_eq hs hp).1 h'] at h1
            exact absurd ((h1).trans (hw1dvd u)) hpprod
        · intro h; exact ⟨r, hr, h, dvd_mul_right _ _⟩
      have hgp : 1 < p.gcd (r*p) := by
        rw [Nat.gcd_eq_left (dvd_mul_left p r)]; exact hp.one_lt
      rw [hP, hL, if_pos hgp]
      omega
    · have hl' : l < n := by omega
      have hput : putE a n (r*p) l = a l := by simp [putE, hln]
      rw [hput]
      have hcop : ¬ 1 < p.gcd (a l) := by
        rw [Nat.Coprime.gcd_eq_one ((Nat.Prime.coprime_iff_not_dvd hp).2 (hpfree l hl'))]
        omega
      rw [if_neg hcop]
      have hP : ((Finset.range (n+1)).filter
          (fun j => j ≠ l ∧ 1 < (putE a n (r*p) j).gcd (a l))).card =
          ((Finset.range n).filter (fun j => j ≠ l ∧ 1 < (a j).gcd (a l))).card +
            (if r ∣ a l then 1 else 0) := by
        rw [Finset.range_add_one, Finset.filter_insert]
        have hcg : (Finset.range n).filter (fun j => j ≠ l ∧ 1 < (putE a n (r*p) j).gcd (a l)) =
            (Finset.range n).filter (fun j => j ≠ l ∧ 1 < (a j).gcd (a l)) := by
          apply Finset.filter_congr
          intro j hj
          have : putE a n (r*p) j = a j := by simp [putE, (Finset.mem_range.1 hj).ne]
          rw [this]
        have hnn : n ∉ (Finset.range n).filter (fun j => j ≠ l ∧ 1 < (a j).gcd (a l)) := by
          simp
        have hpn : putE a n (r*p) n = r*p := by simp [putE]
        rw [hcg, hpn]
        by_cases hrl : r ∣ a l
        · have hc : n ≠ l ∧ 1 < (r*p).gcd (a l) := ⟨fun h => hln h.symm, (hgrp l hl').2 hrl⟩
          rw [if_pos hc, Finset.card_insert_of_notMem hnn, if_pos hrl]
        · have hc : ¬ (n ≠ l ∧ 1 < (r*p).gcd (a l)) := fun h => hrl ((hgrp l hl').1 h.2)
          rw [if_neg hc, if_neg hrl, Nat.add_zero]
      rw [hP]
      have hcl := hcount l hl'
      by_cases hrl : r ∣ a l
      · rw [hw1own l hl' hrl, Finset.card_erase_of_mem (hu0mem l hl' hrl), if_pos hrl]
        have h1 : 1 ≤ ((Finset.univ : Finset (Fin k)).filter
            (fun u => 1 < (w u).gcd (a l))).card :=
          Finset.card_pos.2 ⟨u0, hu0mem l hl' hrl⟩
        omega
      · have hcg : (Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w1 u).gcd (a l)) =
            (Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd (a l)) :=
          Finset.filter_congr (fun u _ => hw1other l hl' hrl u)
        rw [hcg, if_neg hrl]
        omega


/-- Swap two primes `r` and `p` on the level of prime labels. -/
private def tau (r p s : ℕ) : ℕ := if s = r then p else if s = p then r else s

private theorem tau_tau {r p : ℕ} (s : ℕ) : tau r p (tau r p s) = s := by
  unfold tau
  by_cases h1 : s = r
  · subst h1; by_cases h2 : p = s <;> simp [h2]
  · by_cases h2 : s = p
    · subst h2; simp [h1]
    · simp [h1, h2]

private theorem tau_prime {r p s : ℕ} (hr : r.Prime) (hp : p.Prime) (hs : s.Prime) : (tau r p s).Prime := by
  unfold tau; split_ifs <;> assumption

/-- The multiplicative swap of the primes `r` and `p`. -/
private def sw (r p x : ℕ) : ℕ :=
  ordCompl[p] (ordCompl[r] x) * p ^ (x.factorization r) * r ^ (x.factorization p)

private theorem sw_ne_zero {r p x : ℕ} (hr : r.Prime) (hp : p.Prime) (hx : x ≠ 0) : sw r p x ≠ 0 := by
  unfold sw
  have h1 : ordCompl[r] x ≠ 0 := (Nat.ordCompl_pos r hx).ne'
  have h2 : ordCompl[p] (ordCompl[r] x) ≠ 0 := (Nat.ordCompl_pos p h1).ne'
  exact mul_ne_zero (mul_ne_zero h2 (pow_ne_zero _ hp.ne_zero)) (pow_ne_zero _ hr.ne_zero)

private theorem sw_factorization {r p x : ℕ} (hr : r.Prime) (hp : p.Prime) (hrp : r ≠ p) (hx : x ≠ 0)
    (s : ℕ) : (sw r p x).factorization s = x.factorization (tau r p s) := by
  unfold sw
  have h1 : ordCompl[r] x ≠ 0 := (Nat.ordCompl_pos r hx).ne'
  have h2 : ordCompl[p] (ordCompl[r] x) ≠ 0 := (Nat.ordCompl_pos p h1).ne'
  rw [Nat.factorization_mul (mul_ne_zero h2 (pow_ne_zero _ hp.ne_zero)) (pow_ne_zero _ hr.ne_zero),
    Nat.factorization_mul h2 (pow_ne_zero _ hp.ne_zero), Nat.factorization_pow, Nat.factorization_pow,
    Nat.factorization_ordCompl, Nat.factorization_ordCompl, hp.factorization, hr.factorization]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply, smul_eq_mul]
  unfold tau
  by_cases h3 : s = r
  · subst h3
    simp [Finsupp.erase_ne hrp, hrp]
  · by_cases h4 : s = p
    · subst h4
      simp [Ne.symm hrp]
    · simp [Finsupp.erase_ne h3, Finsupp.erase_ne h4, h3, h4]


private theorem sw_dvd_iff {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hrp : r ≠ p) {x s : ℕ} (hx : x ≠ 0) (hs : s.Prime) : s ∣ sw r p x ↔ tau r p s ∣ x := by
  rw [hs.dvd_iff_one_le_factorization (sw_ne_zero hr hp hx), sw_factorization hr hp hrp hx,
    (tau_prime hr hp hs).dvd_iff_one_le_factorization hx]

private theorem sw_gcd {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hrp : r ≠ p) {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    1 < (sw r p x).gcd (sw r p y) ↔ 1 < x.gcd y := by
  have key : ∀ {x y : ℕ}, x ≠ 0 → y ≠ 0 →
      (1 < x.gcd y ↔ ∃ s, s.Prime ∧ s ∣ x ∧ s ∣ y) := by
    intro x y hx hy
    constructor
    · intro h
      obtain ⟨s, hs, hsd⟩ := Nat.exists_prime_and_dvd (show x.gcd y ≠ 1 by omega)
      exact ⟨s, hs, hsd.trans (Nat.gcd_dvd_left _ _), hsd.trans (Nat.gcd_dvd_right _ _)⟩
    · rintro ⟨s, hs, h1, h2⟩
      have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hx)) (Nat.dvd_gcd h1 h2)
      exact lt_of_lt_of_le hs.one_lt this
  rw [key (sw_ne_zero hr hp hx) (sw_ne_zero hr hp hy), key hx hy]
  constructor
  · rintro ⟨s, hs, h1, h2⟩
    exact ⟨tau r p s, tau_prime hr hp hs, (sw_dvd_iff hr hp hrp hx hs).1 h1,
      (sw_dvd_iff hr hp hrp hy hs).1 h2⟩
  · rintro ⟨s, hs, h1, h2⟩
    refine ⟨tau r p s, tau_prime hr hp hs, ?_, ?_⟩
    · rw [sw_dvd_iff hr hp hrp hx (tau_prime hr hp hs), tau_tau]; exact h1
    · rw [sw_dvd_iff hr hp hrp hy (tau_prime hr hp hs), tau_tau]; exact h2

private theorem sw_sw {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hrp : r ≠ p) {x : ℕ} (hx : x ≠ 0) : sw r p (sw r p x) = x := by
  apply Nat.eq_of_factorization_eq (sw_ne_zero hr hp (sw_ne_zero hr hp hx)) hx
  intro s
  rw [sw_factorization hr hp hrp (sw_ne_zero hr hp hx), sw_factorization hr hp hrp hx, tau_tau]

private theorem sw_of_prime {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hrp : r ≠ p) {q : ℕ} (hq : q.Prime) : sw r p q = tau r p q := by
  apply Nat.eq_of_factorization_eq (sw_ne_zero hr hp hq.ne_zero) (tau_prime hr hp hq).ne_zero
  intro s
  rw [sw_factorization hr hp hrp hq.ne_zero, hq.factorization, (tau_prime hr hp hq).factorization,
    Finsupp.single_apply, Finsupp.single_apply]
  have : (q = tau r p s) ↔ (tau r p q = s) := by
    constructor
    · intro h; rw [h, tau_tau]
    · intro h; rw [← h, tau_tau]
  by_cases h : q = tau r p s
  · rw [if_pos h, if_pos (this.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]

private theorem prime_of_sw_prime {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hrp : r ≠ p) {x : ℕ} (hx : x ≠ 0) (h : (sw r p x).Prime) : x.Prime := by
  have := sw_of_prime hr hp hrp h
  rw [sw_sw hr hp hrp hx] at this
  rw [this]; exact tau_prime hr hp h

private theorem sw_fix {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hrp : r ≠ p) {x : ℕ} (hx : x ≠ 0) (h1 : ¬ r ∣ x) (h2 : ¬ p ∣ x) : sw r p x = x := by
  apply Nat.eq_of_factorization_eq (sw_ne_zero hr hp hx) hx
  intro s
  rw [sw_factorization hr hp hrp hx]
  unfold tau
  split_ifs with h3 h4
  · subst h3
    rw [Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_eq_zero_of_not_dvd h2]
  · subst h4
    rw [Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_eq_zero_of_not_dvd h2]
  · rfl

private theorem sw_lt {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hrp : r ≠ p) {x : ℕ} (hx : x ≠ 0) (hpr : p < r) (h1 : r ∣ x) (h2 : ¬ p ∣ x) : sw r p x < x := by
  have hfp : x.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h2
  have hc : ordCompl[r] x ≠ 0 := (Nat.ordCompl_pos r hx).ne'
  have hcp : ordCompl[p] (ordCompl[r] x) = ordCompl[r] x := by
    have : (ordCompl[r] x).factorization p = 0 := by
      rw [Nat.factorization_ordCompl, Finsupp.erase_ne (Ne.symm hrp)]; exact hfp
    rw [this, pow_zero, Nat.div_one]
  have hv : 1 ≤ x.factorization r := (hr.dvd_iff_one_le_factorization hx).1 h1
  unfold sw
  rw [hcp, hfp, pow_zero, mul_one]
  conv_rhs => rw [← Nat.ordProj_mul_ordCompl_eq_self x r]
  rw [mul_comm (ordProj[r] x)]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.pos_of_ne_zero hc)
  exact Nat.pow_lt_pow_left hpr (by omega)


private theorem sw_valid {f : ℕ → ℕ} {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hrp : r ≠ p)
    (hf : Valid f) : Valid (fun m => sw r p (f m)) := by
  refine ⟨fun m => ⟨Nat.pos_of_ne_zero (sw_ne_zero hr hp (hf.1 m).1.ne'),
    fun h => (hf.1 m).2 (prime_of_sw_prime hr hp hrp (hf.1 m).1.ne' h)⟩, fun m => ?_⟩
  have : {l : ℕ | l ≠ m ∧ 1 < (sw r p (f l)).gcd (sw r p (f m))} =
      {l : ℕ | l ≠ m ∧ 1 < (f l).gcd (f m)} := by
    ext l
    simp only [Set.mem_setOf_eq]
    rw [sw_gcd hr hp hrp (hf.1 l).1.ne' (hf.1 m).1.ne']
  rw [this]; exact hf.2 m


/-- Find a cheaper feasible entry when every previous term has at most two distinct prime factors
and no prime `r` passes the capacity test of `cap_step`. -/
def H1 : Prop :=
  let feasible := fun (m : ℕ) (b : ℕ → ℕ) =>
    (∀ i < m, 0 < b i ∧ ¬(b i).Prime) ∧
    ∃ k ≤ m*m, ∃ w : Fin k → ℕ,
      (∀ u, 0 < w u ∧ w u ∣ (Finset.range m).prod b) ∧
      ∀ i < m, ((Finset.range m).filter (fun j => j ≠ i ∧ 1 < (b j).gcd (b i))).card +
        ((Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd (b i))).card = i
  let put := fun (b : ℕ → ℕ) (i v j : ℕ) => if j=i then v else b j
  ∀ (n : ℕ) (a : ℕ → ℕ) (p : ℕ), 1 < n →
  feasible n a → (∀ i < n, ∀ v < a i, ¬feasible (i+1) (put a i v)) → (p.Prime ∧ (∀ i < n, ¬p ∣ a i) ∧ ∀ q < p, q.Prime → ∃ i < n, q ∣ a i) →
  (¬ ∃ (t r : ℕ) (Q O : Finset ℕ), t < n ∧ r.Prime ∧ r ∣ a t ∧ (∀ q ∈ Q, q.Prime) ∧
    (∀ o < n, r ∣ a o → ∀ s, s.Prime → s ∣ a o → s = r ∨ s ∈ Q) ∧
    (∀ o ∈ O, o < n) ∧ (∀ q ∈ Q, ∃ o ∈ O, q ∣ a o) ∧
    ∑ o ∈ O, (o - ((Finset.range n).filter (fun j => j ≠ o ∧ 1 < (a j).gcd (a o))).card) <
      t - ((Finset.range n).filter (fun j => j ≠ t ∧ 1 < (a j).gcd (a t))).card) →
  (∀ i < n, (a i).primeFactors.card ≤ 2) →
  ∃ v < p^2, feasible (n+1) (put a n v)

/-- Find a cheaper feasible entry when some previous term already has three or more distinct prime factors
and no prime `r` passes the capacity test of `cap_step`. -/
def H2 : Prop :=
  let feasible := fun (m : ℕ) (b : ℕ → ℕ) =>
    (∀ i < m, 0 < b i ∧ ¬(b i).Prime) ∧
    ∃ k ≤ m*m, ∃ w : Fin k → ℕ,
      (∀ u, 0 < w u ∧ w u ∣ (Finset.range m).prod b) ∧
      ∀ i < m, ((Finset.range m).filter (fun j => j ≠ i ∧ 1 < (b j).gcd (b i))).card +
        ((Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd (b i))).card = i
  let put := fun (b : ℕ → ℕ) (i v j : ℕ) => if j=i then v else b j
  ∀ (n : ℕ) (a : ℕ → ℕ) (p : ℕ), 1 < n →
  feasible n a → (∀ i < n, ∀ v < a i, ¬feasible (i+1) (put a i v)) → (p.Prime ∧ (∀ i < n, ¬p ∣ a i) ∧ ∀ q < p, q.Prime → ∃ i < n, q ∣ a i) →
  (¬ ∃ (t r : ℕ) (Q O : Finset ℕ), t < n ∧ r.Prime ∧ r ∣ a t ∧ (∀ q ∈ Q, q.Prime) ∧
    (∀ o < n, r ∣ a o → ∀ s, s.Prime → s ∣ a o → s = r ∨ s ∈ Q) ∧
    (∀ o ∈ O, o < n) ∧ (∀ q ∈ Q, ∃ o ∈ O, q ∣ a o) ∧
    ∑ o ∈ O, (o - ((Finset.range n).filter (fun j => j ≠ o ∧ 1 < (a j).gcd (a o))).card) <
      t - ((Finset.range n).filter (fun j => j ≠ t ∧ 1 < (a j).gcd (a t))).card) →
  (∃ i < n, 2 < (a i).primeFactors.card) →
  ∃ v < p^2, feasible (n+1) (put a n v)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395970.main := by
  intro h1 h2 a hx n hn
  rintro ⟨p,hp,square⟩
  have noCheaper (i y : ℕ) (hy:y < a i) : ¬ PrefixFeasible (i+1) (withEntry a i y) := by
    intro hv
    have he := (eligible_next ..).mp hv
    have hm : y∈{v : ℕ | ∃ f, Valid f ∧ (∀ j, j < i → f j=a j) ∧ f i=v} := he
    have hle := Nat.sInf_le hm
    rw [← hx i] at hle
    omega
  let s := {v : ℕ | ∃ f, Valid f ∧ (∀ i,i < n → f i=a i) ∧ f n=v}
  have hs : s.Nonempty := by
    by_contra! he
    have hh : a n=0 := by simpa [s,he] using hx n
    rw [square] at hh
    exact (pow_ne_zero 2 hp.ne_zero) hh
  have hm := Nat.sInf_mem hs
  rw [← show a n=sInf s from hx n] at hm
  obtain ⟨f,hf,ha,hfn⟩ := hm
  have hcomp : PrefixFeasible n a := compact_of_valid hf ha
  have earliest : MinimalPrefix a n := fun i _ v hv => noCheaper i v hv
  have fp : FirstUnusedPrime a n p := by
    refine ⟨hp,?_,?_⟩
    · intro i hi
      rw [← ha i hi]
      exact square_fresh hf hp (hfn.trans square) hi
    · intro q hq hprime
      by_contra! hadd
      have hlt : q^2 < a n := by rw [square]; exact Nat.pow_lt_pow_left hq (by decide)
      exact noCheaper n _ hlt (append_fresh_square hcomp hprime hadd)
  by_cases hpriv : ∃ (t r : ℕ) (Q O : Finset ℕ), t < n ∧ r.Prime ∧ r ∣ a t ∧ (∀ q ∈ Q, q.Prime) ∧
      (∀ o < n, r ∣ a o → ∀ s, s.Prime → s ∣ a o → s = r ∨ s ∈ Q) ∧
      (∀ o ∈ O, o < n) ∧ (∀ q ∈ Q, ∃ o ∈ O, q ∣ a o) ∧
      ∑ o ∈ O, (o - ((Finset.range n).filter (fun j => j ≠ o ∧ 1 < (a j).gcd (a o))).card) <
        t - ((Finset.range n).filter (fun j => j ≠ t ∧ 1 < (a j).gcd (a t))).card
  · obtain ⟨t, r, Q, O, ht, hr, hrt, hQp, hQ, hO, hQO, hsum⟩ := hpriv
    have hne : r ≠ p := fun h => fp.2.1 t ht (h ▸ hrt)
    -- `r < p`: otherwise swap `r` and `p` in a valid extension; at the first index `i` where
    -- `r` appears this gives a smaller feasible entry.
    have hrp : r < p := by
      by_contra hge
      have hpr : p < r := lt_of_le_of_ne (not_lt.mp hge) (Ne.symm hne)
      have hex : ∃ i, r ∣ a i := ⟨t, hrt⟩
      have hit : Nat.find hex ≤ t := Nat.find_min' hex hrt
      have hi : Nat.find hex < n := by omega
      have hri : r ∣ a (Nat.find hex) := Nat.find_spec hex
      obtain ⟨g, hg, hga⟩ := valid_of_compact hcomp
      have hsw := sw_valid hr hp hne hg
      have hfe : PrefixFeasible (Nat.find hex + 1)
          (withEntry a (Nat.find hex) (sw r p (a (Nat.find hex)))) := by
        refine compact_of_valid hsw (fun l hl => ?_)
        by_cases hli : l = Nat.find hex
        · rw [hli]; simp [withEntry, hga _ hi]
        · have hl' : l < n := by omega
          have hl'' : l < Nat.find hex := by omega
          simp only [withEntry, hli, if_false, hga l hl']
          exact sw_fix hr hp hne (hcomp.1 l hl').1.ne' (Nat.find_min hex hl'') (fp.2.1 l hl')
      exact noCheaper _ _ (sw_lt hr hp hne (hcomp.1 _ hi).1.ne' hpr hri (fp.2.1 _ hi)) hfe
    have hF : Feas n a := hcomp
    have hstep := cap_step hF ht hr hp hrt fp.2.1 hQp hQ hO hQO hsum
    have hlt : r * p < a n := by
      rw [square, sq]
      exact Nat.mul_lt_mul_of_pos_right hrp hp.pos
    exact noCheaper n _ hlt hstep
  by_cases simple : ∀ i < n, (a i).primeFactors.card ≤ 2
  · obtain ⟨v,hlt,hv⟩ := h1 n a p hn hcomp earliest fp hpriv simple
    exact noCheaper n v (square ▸ hlt) hv
  · push Not at simple
    obtain ⟨v,hlt,hv⟩ := h2 n a p hn hcomp earliest fp hpriv simple
    exact noCheaper n v (square ▸ hlt) hv


end OMA.R_oeis_a395970_R2
