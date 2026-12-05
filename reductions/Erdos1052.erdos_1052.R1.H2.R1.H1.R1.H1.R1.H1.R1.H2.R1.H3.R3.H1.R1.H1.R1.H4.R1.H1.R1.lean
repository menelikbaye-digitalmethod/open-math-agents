import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H4_R1
/- The finite search, dyadic normalization and row verifier are adapted from hkvst, PR 87843, with the path and Mersenne bounds of adammcarter, the resource interpretation of nocluetoday, the cutoff estimate of alanaut24, and the internal-prime strategy of ruben-deev. This file uses the four seeds derived by manolosake in PR 83986. kunyoungparkk reported the 257560-state count for the first seed on the parent board (note 405422), confirming the earlier numerical exclusion of drdedge. The two residual bounds below isolate the successors 103 and 127 after 47 and 61. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H4_R1_H1_R1
open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound tail_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B
   two_pow_of_no_odd_prime)
def H1 : Prop := ∀ R : Finset ℕ,
    (∀ r ∈ R, r.Prime ∧ 103 < r ∧ r ∉ ({5,7,11,13,17,19,23,31,37,43,137,547} : Finset ℕ)) →
    (∃ a : ℕ, (∏ r ∈ R, (r+1)) ∣ 2^a*723782751*(∏ r ∈ R, r)) →
    2^31*(∏ r ∈ R, (r+1)) < 2171348253*(∏ r ∈ R, r) →
    2^256*2171348253*(∏ r ∈ R, r) ≤ (2^256+1)*2^31*(∏ r ∈ R, (r+1)) → False

def H2 : Prop := ∀ R : Finset ℕ,
    (∀ r ∈ R, r.Prime ∧ 127 < r ∧ r ∉ ({5,7,11,13,17,19,23,31,37,43,137,547} : Finset ℕ)) →
    (∃ a : ℕ, (∏ r ∈ R, (r+1)) ∣ 2^a*11601605067*(∏ r ∈ R, r)) →
    2^35*(∏ r ∈ R, (r+1)) < 34804815201*(∏ r ∈ R, r) →
    2^256*34804815201*(∏ r ∈ R, r) ≤ (2^256+1)*2^35*(∏ r ∈ R, (r+1)) → False

section

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem mathematicalBridge (divisor : ℕ → ℕ)
    (supplies :
  let fixed : Finset ℕ := {5,7,11,13,17,19,23,31,37,43,137,547}
  let cutoff (A B e : ℕ) := 4 + (2*e+4)*2^256*A / (A*2^256-B*(2^256+1))
  let properFactor (p f : ℕ) : Bool := decide (1 < f ∧ f < p) && (p%f == 0)
  let knownComposite (n : ℕ) : Bool := properFactor n (divisor n)
  let jump (p : ℕ) : ℕ :=
    if knownComposite (2*p-1) then
      if knownComposite (4*p-1) then
        if knownComposite (6*p-1) then 4 else 3
      else 2
    else 1
  let Entry := ℕ × ℕ × List ℕ × ℕ
  let gather (f : ℕ → List ℕ → Option (List Entry)) (H : ℕ) (O : List ℕ) : ℕ → List ℕ → Option (List Entry) :=
    List.rec (motive := fun _ : List ℕ => ℕ → List ℕ → Option (List Entry)) f
      (fun c _ recur d kept => do
        let left ← recur d (c::kept)
        if H < 2*(c*d) then return left
        let right ← recur (c*d) kept
        return left ++ right) O
  let descending (a b : Entry) : Prop := b.1 ≤ a.1
  letI : DecidableRel descending := fun a b => Nat.decLe b.1 a.1
  let sweep (test : Entry → Bool) (U : ℕ) (xs : List Entry) : ℕ → ℕ → Bool :=
    List.rec (motive := fun _ : List Entry => ℕ → ℕ → Bool) (fun _ _ => true)
      (fun e _ recur X Y =>
        let X' := X*(e.2.2.2*e.1-1)
        let Y' := Y*(e.2.2.2*(e.1+1))
        (decide (U ≤ e.1) || decide (Y' < X') || test e) && recur X' Y') xs
  let dynamicAccept (witness : ℕ → ℕ) (p : ℕ) : Bool :=
    !(knownComposite p || properFactor p (witness p))
  let dynamicEntries (wit : ℕ → ℕ) (w L H : ℕ) (kept : List ℕ) : List Entry :=
    let ps := (List.range ((H / w).log2)).map (fun j => 2^(j+1)*w-1)
    (ps.filter (fun p => decide (L ≤ p ∧ p < H) && (decide (547 < p) || decide (p ∉ fixed)) && dynamicAccept wit p)).map
      (fun p => ⟨p,w,kept,jump p⟩)
  let dynamicCollect (wit : ℕ → ℕ) (L H : ℕ) (O : List ℕ) : Option (List Entry) :=
    gather (fun w kept => some (dynamicEntries wit w L H kept)) H O 1 []
  let dynamicOrdered (pool : ℕ → ℕ) (cut : ℕ → ℕ → List ℕ → Bool) (fuel : ℕ) : ℕ → ℕ → List ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → Bool) (fun _ _ _ => false)
      (fun _ recur N t O =>
        if cut N t O then true else
          let A := 3*O.prod
          let B := 2^t
          let U := cutoff A B O.length
          let L := max N (B/(A-B)+1)
          let H := 8*U
          let X := 2^256*A*(H-1)^O.length*(H-3)
          let Y := (2^256+1)*B*(H+1)^(O.length+1)
          decide (B*(2^256+1) < A*2^256) && (decide (U ≤ L) ||
            match dynamicCollect pool L H O with
            | none => false
            | some cs => sweep (fun e => recur (e.1+1) (t+((e.1+1)/e.2.1).log2) (e.1::e.2.2.1))
              U (cs.insertionSort descending) X Y)) fuel
  let witness (_ : ℕ) : ℕ := 1
  let marked (xs : List (ℕ × ℕ × List ℕ)) (N t : ℕ) (O : List ℕ) : Bool :=
    xs.any (fun x => x.1 == N && x.2.1 == t && x.2.2 == O)
  ∀ P : (ℕ × ℕ × List ℕ) → Prop,
    (∀ (s : ℕ × ℕ × List ℕ) (xs : List (ℕ × ℕ × List ℕ)), (∀ r ∈ xs, P r) →
      ∀ fuel : ℕ, dynamicOrdered witness (marked xs) fuel s.1 s.2.1 s.2.2 = true → P s) →
    P (104,31,[103,3,19,43,47,61]) → P (128,35,[127,3,13,19,43,47,61]) →
    P (48,27,[3,13,19,31,43,47]) ∧ P (72,26,[13,19,31,43,71]) ∧ P (114,24,[3,13,31,43,113]) ∧ P (192,29,[3,13,19,31,43,191])) : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H4_R1.H1 := by
  intro hyp1 hyp2
  let fixed : Finset ℕ := {5,7,11,13,17,19,23,31,37,43,137,547}

  have factorProduct (S : Finset ℕ) (pr : ∀ x ∈ S, x.Prime) (r : ℕ) :
      (∏ x ∈ S, x).factorization r = if r ∈ S then 1 else 0 := by
    classical
    rw [Nat.factorization_prod (fun x hx => (pr x hx).ne_zero), Finsupp.finsetSum_apply]
    have eq : ∀ x ∈ S, x.factorization r = if r = x then 1 else 0 := by
      intro x hx
      rw [(pr x hx).factorization, Finsupp.single_apply]
      simp [eq_comm]
    rw [Finset.sum_congr rfl eq]
    simp

  have factorBudget {R F : Finset ℕ} (prime : ∀ q ∈ R ∪ F, q.Prime)
      (separate : Disjoint R F) {a : ℕ}
      (ledger : (∏ q ∈ R,(q+1)) ∣ 2^a * (∏ q ∈ F,q) * ∏ q ∈ R,q)
      {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
      ∑ q ∈ R, (q+1).factorization r ≤ if r ∈ R ∪ F then 1 else 0 := by
    have target : (∏ q ∈ R,(q+1)) ∣ 2^a * ∏ q ∈ R ∪ F,q := by
      rw [Finset.prod_union separate]
      simpa only [mul_assoc, mul_left_comm, mul_comm] using ledger
    have npos := Finset.prod_ne_zero_iff.mpr (fun q hq => (prime q hq).ne_zero)
    have zero : (2^a).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)))
    have sp : (∏ q ∈ R, (q+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q)
    have tp : 2^a * (∏ q ∈ R ∪ F,q) ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ (by decide)) npos
    have val := (Nat.factorization_le_iff_dvd sp tp).mpr target r
    simpa only [Nat.factorization_prod (fun q _ => Nat.succ_ne_zero q), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by positivity : 2^a ≠ 0) npos, Finsupp.add_apply, zero, zero_add,
      factorProduct (R ∪ F) prime r] using val

  let weight (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

  have tailEstimate {R F : Finset ℕ} {N : ℕ} (hN : 5 ≤ N)
      (large : ∀ q ∈ R, N ≤ q) (prime : ∀ q ∈ R ∪ F, q.Prime)
      (budget : ∀ r : ℕ, r.Prime → r ≠ 2 →
        ∑ q ∈ R, (q+1).factorization r ≤ if r ∈ R ∪ F then 1 else 0) :
      ∏ q ∈ R, (1 + 1/(q:ℚ)) ≤ weight N ^ F.card * (((N:ℚ)+1)/((N:ℚ)-3)) := by
    classical
    obtain ⟨g,hg⟩ := exists_child ∅
    have pr (p : ℕ) (hp : p ∈ R) := prime p (Finset.mem_union_left _ hp)
    have demand {q r : ℕ} (hd : r ∣ q+1) (hr : r.Prime) : 1 ≤ (q+1).factorization r :=
      hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
    have info (p : ℕ) (hp : p ∈ R) (hne : g p ≠ 1) :
        (g p).Prime ∧ g p ≠ 2 ∧ g p ∈ R ∪ F ∧ 2 * g p ≤ p+1 := by
      obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 hne
      have d := demand (hg p).1 hr
      have le := Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization (g p)) (fun q _ => Nat.zero_le _) hp
      have b := budget (g p) hr h2
      have mem : g p ∈ R ∪ F := by by_contra h; rw [if_neg h] at b; omega
      exact ⟨hr,h2,mem,two_mul_le hr h2 (pr p hp) (by have := large p hp; omega) (hg p).1⟩
    have unique {p q : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hne : g p ≠ 1) (eq : g p = g q) : p = q := by
      by_contra ne
      obtain ⟨hr,h2,hm,_⟩ := info p hp hne
      have dp := demand (hg p).1 hr
      have dq := demand (show g p ∣ q+1 by rw [eq]; exact (hg q).1) hr
      have pair : ({p,q} : Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
      have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => (z+1).factorization (g p)) pair (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair ne] at le
      have b := budget (g p) hr h2
      rw [if_pos hm] at b
      omega
    have internal {p : ℕ} (h : g p ∈ R) : g p ≠ 1 := fun eq => (pr _ h).ne_one eq
    have paths := path_bound g weight R.card R rfl (fun q hq => (pr q hq).pos)
      (fun p hp h => by have k := (info p hp (internal h)).2.2.2; have := (pr _ h).two_le; omega)
      (fun p hp q hq h eq => unique hp hq (internal h) eq)
      (fun p hp => one_add_le_B (pr p hp).two_le)
      (fun p hp h => B_step (pr _ h).two_le (info p hp (internal h)).2.2.2)
    let B := R.filter (fun p => g p ∉ R)
    let V := B.filter (fun p => g p ≠ 1)
    let M := B.filter (fun p => ¬ g p ≠ 1)
    have inR {p : ℕ} (h : p ∈ B) : p ∈ R := (Finset.mem_filter.mp h).1
    have cardV : V.card ≤ F.card := Finset.card_le_card_of_injOn g (by
      intro p hp
      obtain ⟨hb,hne⟩ := Finset.mem_filter.mp hp
      exact (Finset.mem_union.mp (info p (inR hb) hne).2.2.1).resolve_left (Finset.mem_filter.mp hb).2)
      (by
        intro p hp q hq eq
        exact unique (inR (Finset.mem_filter.mp hp).1) (inR (Finset.mem_filter.mp hq).1)
          (Finset.mem_filter.mp hp).2 eq)
    have hV : ∏ p ∈ V, weight p ≤ weight N ^ V.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod
      · intro p hp; exact B_nonneg (pr _ (inR (Finset.mem_filter.mp hp).1)).pos
      · intro p hp; exact B_anti (by omega) (large p (inR (Finset.mem_filter.mp hp).1))
    have form (q : ℕ) (hq : q ∈ M) : ∃ k, q+1=2^k := by
      apply two_pow_of_no_odd_prime
      intro c hc h2 hd
      exact Finset.notMem_empty c ((hg q).2.1 (not_not.mp (Finset.mem_filter.mp hq).2) c hc h2 hd)
    have hM : ∏ p ∈ M, weight p ≤ ((N:ℚ)+1)/((N:ℚ)-3) := by
      apply tail_bound _ _ N rfl (by omega) (fun q h => large q (inR (Finset.mem_filter.mp h).1))
      intro p hp q hq lt
      obtain ⟨i,hi⟩ := form p hp
      obtain ⟨j,hj⟩ := form q hq
      have hij : i < j := by by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hij)
      rw [pow_succ] at this
      omega
    have one : 1 ≤ weight N := by
      have nn : (5:ℚ) ≤ N := by exact_mod_cast hN
      unfold weight
      rw [le_div_iff₀ (by linarith)]
      linarith
    have nonneg : 0 ≤ ∏ p ∈ M, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (inR (Finset.mem_filter.mp hp).1)).pos)
    calc
      _ ≤ ∏ p ∈ B, weight p := paths
      _ = (∏ p ∈ V, weight p) * ∏ p ∈ M, weight p := (Finset.prod_filter_mul_prod_filter_not B (fun p => g p ≠ 1) weight).symm
      _ ≤ _ := mul_le_mul (hV.trans (pow_le_pow_right₀ one cardV)) hM nonneg (pow_nonneg (zero_le_one.trans one) _)

  let splits (O : List ℕ) : List (ℕ × List ℕ) :=
    List.rec (motive := fun _ : List ℕ => List (ℕ × List ℕ)) [(1,[])]
      (fun c _ rest => rest.map (fun u => (u.1, c::u.2)) ++ rest.map (fun u => (c*u.1,u.2))) O

  have split_of_dvd : ∀ (O : List ℕ), (∀ c ∈ O, c.Prime) →
      ∀ w : ℕ, w ∣ O.prod → ∃ F, (w,F) ∈ splits O := by
    let rec recurse_split_of_dvd : ∀ (O : List ℕ), (∀ c ∈ O, c.Prime) →
        ∀ w : ℕ, w ∣ O.prod → ∃ F, (w,F) ∈ splits O
      | [], _, w, hw => by
        have h : w = 1 := Nat.dvd_one.mp hw
        exact ⟨[], by simp [splits,h]⟩
      | c :: cs, prime, w, hw => by
        have pc := prime c List.mem_cons_self
        have rest : ∀ x ∈ cs, x.Prime := fun x hx => prime x (List.mem_cons_of_mem _ hx)
        rw [List.prod_cons] at hw
        by_cases hc : c ∣ w
        · obtain ⟨d,rfl⟩ := hc
          obtain ⟨F,hF⟩ := recurse_split_of_dvd cs rest d (Nat.dvd_of_mul_dvd_mul_left pc.pos hw)
          exact ⟨F, List.mem_append_right _ (List.mem_map.mpr ⟨(d,F),hF,rfl⟩)⟩
        · have cop : w.Coprime c := (pc.coprime_iff_not_dvd.mpr hc).symm
          obtain ⟨F,hF⟩ := recurse_split_of_dvd cs rest w (cop.dvd_of_dvd_mul_left hw)
          exact ⟨c::F, List.mem_append_left _ (List.mem_map.mpr ⟨(w,F),hF,rfl⟩)⟩
    exact @recurse_split_of_dvd

  have split_resources : ∀ {O : List ℕ} {d : ℕ} {F : List ℕ},
      (d,F) ∈ splits O → F.Sublist O ∧ O.prod = d*F.prod := by
    let rec recurse_split_resources : ∀ {O : List ℕ} {d : ℕ} {F : List ℕ},
        (d,F) ∈ splits O → F.Sublist O ∧ O.prod = d*F.prod
      | [], _, _, h => by
        simp only [splits,List.mem_singleton,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        simp
      | c::cs, _, _, h => by
        rcases List.mem_append.mp h with h | h
        · obtain ⟨⟨v,W⟩,hw,hp⟩ := List.mem_map.mp h
          cases hp
          obtain ⟨hs,he⟩ := recurse_split_resources hw
          exact ⟨hs.cons_cons _, by simp only [List.prod_cons,he]; ring⟩
        · obtain ⟨⟨v,W⟩,hw,hp⟩ := List.mem_map.mp h
          cases hp
          obtain ⟨hs,he⟩ := recurse_split_resources hw
          exact ⟨hs.cons _, by simp only [List.prod_cons,he]; ring⟩
    exact @recurse_split_resources

  let Feasible (R : Finset ℕ) (O : List ℕ) (N A B : ℕ) : Prop :=
      (∀ q ∈ R, q.Prime ∧ 3 < q) ∧
      (∀ q ∈ O, q.Prime) ∧
      (O.Nodup) ∧
      (∀ q ∈ O, q ∉ R) ∧
      (∀ q ∈ fixed, q ∉ R) ∧
      (∀ q ∈ R, N ≤ q) ∧
      (∃ a : ℕ, (∏ q ∈ R, (q+1)) ∣ 2^a * O.prod * ∏ q ∈ R,q) ∧
      (B * (∏ q ∈ R,(q+1)) < A * ∏ q ∈ R,q) ∧
      (2^256 * A * (∏ q ∈ R,q) ≤ (2^256+1) * B * ∏ q ∈ R,(q+1))

  have least_shape {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ}
      (s : Feasible R O N A B) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q) :
      ∃ i d F, 1 ≤ i ∧ (d,F) ∈ splits O ∧ p+1 = 2^i*d := by
    obtain ⟨i,d,hd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (Nat.succ_ne_zero _) 2 (by decide)
    have pr := (s.1 p hp).1
    have pgt := (s.1 p hp).2
    have evenSucc : 2 ∣ p+1 := by rcases pr.eq_two_or_odd with h|h <;> omega
    have ipos : 1 ≤ i := by
      by_contra! hz
      have : i=0 := by omega
      rw [this,pow_zero,one_mul] at eq
      exact hd (eq ▸ evenSucc)
    have cop : d.Coprime (∏ q ∈ R,q) := Nat.coprime_prod_right_iff.mpr (fun q hq => by
      refine ((s.1 q hq).1.coprime_iff_not_dvd.mpr ?_).symm
      intro h
      have hdvd : q ∣ p+1 := eq ▸ h.trans (dvd_mul_left _ _)
      have bound := two_mul_le (s.1 q hq).1 (by have := (s.1 q hq).2; omega)
        pr (by omega) hdvd
      have := least q hq
      omega)
    obtain ⟨a,ledger⟩ := s.2.2.2.2.2.2.1
    have dd : d ∣ 2^a*O.prod*(∏ q ∈ R,q) :=
      (show d ∣ p+1 by rw [eq]; exact dvd_mul_left _ _).trans
        ((Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp).trans ledger)
    have copTwo : d.Coprime (2^a) := (Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.pow_right a
    obtain ⟨F,hF⟩ := split_of_dvd O s.2.1 d (copTwo.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right dd))
    exact ⟨i,d,F,ipos,hF,eq⟩

  have next_state {R : Finset ℕ} {O F : List ℕ} {N A B p i d : ℕ}
      (s : Feasible R O N A B) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q)
      (hf : (d,F) ∈ splits O) (eq : p+1=2^i*d) :
      Feasible (R.erase p) (p::F) (p+1) (A*p) (B*(p+1)) := by
    obtain ⟨sub,prodF⟩ := split_resources hf
    have hsucc := Finset.mul_prod_erase R (fun q : ℕ => q+1) hp
    have hprod := Finset.mul_prod_erase R (fun q : ℕ => q) hp
    have pnot : p ∉ F := fun h => s.2.2.2.1 p (sub.subset h) hp
    refine ⟨fun q hq => s.1 q (Finset.mem_of_mem_erase hq), ?_,
      List.nodup_cons.mpr ⟨pnot,s.2.2.1.sublist sub⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|h
      · exact (s.1 _ hp).1
      · exact s.2.1 q (sub.subset h)
    · intro q hq hR
      rcases List.mem_cons.mp hq with rfl|h
      · exact (Finset.mem_erase.mp hR).1 rfl
      · exact s.2.2.2.1 q (sub.subset h) (Finset.mem_of_mem_erase hR)
    · exact fun q hq h => s.2.2.2.2.1 q hq (Finset.mem_of_mem_erase h)
    · intro q hq
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
      have := least q mem
      omega
    · obtain ⟨a,k,hk⟩ := s.2.2.2.2.2.2.1
      have dp : 0 < d := by
        by_contra! h
        have hz : d = 0 := by omega
        simp [hz] at eq
      refine ⟨a,2^i*k,?_⟩
      apply Nat.eq_of_mul_eq_mul_left dp
      calc
        _ = 2^a * O.prod * (∏ q ∈ R,q) := by rw [←hprod,prodF]; simp only [List.prod_cons]; ring
        _ = _ := hk.trans (by rw [←hsucc,eq]; ring)
    · have h := s.2.2.2.2.2.2.2.1
      rw [←hsucc,←hprod] at h
      simpa only [mul_assoc] using h
    · have h := s.2.2.2.2.2.2.2.2
      rw [←hsucc,←hprod] at h
      simpa only [mul_assoc] using h

  let cutoff (A B e : ℕ) := 4 + (2*e+4)*2^256*A / (A*2^256-B*(2^256+1))

  let tailCheck (A B E U : ℕ) : Bool :=
    decide (5 ≤ U) && decide ((2^256+1)*B*(U+1)^(E+1) < 2^256*A*(U-1)^E*(U-3))

  have tail_loss (x : ℕ) : ∀ e : ℕ,
      (x+4)^(e+1) ≤ (x+2)^e*x + (2*e+4)*(x+4)^e := by
    let rec recurse_tail_loss (x : ℕ) : ∀ e : ℕ,
        (x+4)^(e+1) ≤ (x+2)^e*x + (2*e+4)*(x+4)^e
      | 0 => by simp
      | e+1 => by
        have h := Nat.mul_le_mul_right (x+4) (recurse_tail_loss x e)
        have hsmall : (x+2)^e*x ≤ (x+4)^(e+1) := by
          rw [pow_succ]
          exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) e) (by omega)
        calc
          (x+4)^(e+1+1) ≤ ((x+2)^e*x + (2*e+4)*(x+4)^e)*(x+4) := by simpa only [pow_succ (x+4) (e+1)] using h
          _ = (x+2)^(e+1)*x + (2*e+4)*(x+4)^(e+1) + 2*((x+2)^e*x) := by ring
          _ ≤ (x+2)^(e+1)*x + (2*e+4)*(x+4)^(e+1) + 2*(x+4)^(e+1) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left 2 hsmall) _
          _ = (x+2)^(e+1)*x + (2*(e+1)+4)*(x+4)^(e+1) := by ring
    exact @recurse_tail_loss x

  have cutoff_valid (A B e : ℕ) (hdelta : B*(2^256+1) < A*2^256) :
      tailCheck A B e (cutoff A B e) = true := by
    let c := A*2^256
    let b := B*(2^256+1)
    let d := c-b
    let g := 2*e+4
    let x := 1+g*c/d
    have hd : 0 < d := by dsimp [d,c,b]; omega
    have hdc : d+b=c := Nat.sub_add_cancel (by exact Nat.le_of_lt hdelta)
    have hg : g*c < (x+4)*d := (Nat.div_lt_iff_lt_mul hd).1 (by dsimp [x]; omega)
    have hs : b*(x+4) + g*c < c*(x+4) := by
      calc
        b*(x+4) + g*c < b*(x+4) + (x+4)*d := Nat.add_lt_add_left hg _
        _ = c*(x+4) := by rw [← hdc]; ring
    have hxpos : 0 < (x+4)^e := by positivity
    have hmul := Nat.mul_lt_mul_of_pos_right hs hxpos
    have hloss := Nat.mul_le_mul_left c (tail_loss x e)
    have hstrict : b*(x+4)^(e+1) + c*(g*(x+4)^e) < c*(x+4)^(e+1) := by
      convert hmul using 1 <;> ring
    have hbound : c*(x+4)^(e+1) ≤ c*((x+2)^e*x) + c*(g*(x+4)^e) := by
      simpa only [Nat.mul_add, g] using hloss
    have hh : b*(x+4)^(e+1) < c*((x+2)^e*x) :=
      Nat.lt_of_add_lt_add_right (hstrict.trans_le hbound)
    have heq : cutoff A B e = x+3 := by
      dsimp only [cutoff,x,g,c,d,b]
      rw [show (2*e+4)*2^256*A = (2*e+4)*(A*2^256) by ring]
      omega
    have hc : 0 < c := by omega
    have hdiv : 0 < g*c/d := by
      apply Nat.div_pos
      · have hg1 : 1 ≤ g := by dsimp [g]; omega
        exact (by omega : d ≤ c).trans (Nat.le_mul_of_pos_left c (by omega))
      · exact hd
    have hx2 : 2 ≤ x := by dsimp only [x]; omega
    simp only [tailCheck, heq, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [show x+3-1=x+2 by omega, show x+3-3=x by omega, show x+3+1=x+4 by omega]
    simpa only [b,c,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

  have ratio_bound {R : Finset ℕ} {O : List ℕ} {N A B U : ℕ}
      (s : Feasible R O N A B) (hU : tailCheck A B O.length U = true) :
      ∃ p ∈ R, p < U := by
    classical
    by_contra! no
    simp only [tailCheck, Bool.and_eq_true, decide_eq_true_eq] at hU
    obtain ⟨h5,hn⟩ := hU
    obtain ⟨a,hled⟩ := s.2.2.2.2.2.2.1
    have ids : (∏ q ∈ O.toFinset,q) = O.prod := by rw [List.prod_toFinset _ s.2.2.1,List.map_id']
    rw [←ids] at hled
    have primes : ∀ q ∈ R ∪ O.toFinset, q.Prime := by
      intro q hq
      exact (Finset.mem_union.mp hq).elim (fun h => (s.1 q h).1) (fun h => s.2.1 q (List.mem_toFinset.mp h))
    have sep : Disjoint R O.toFinset := Finset.disjoint_left.mpr (fun q hR hF => s.2.2.2.1 q (List.mem_toFinset.mp hF) hR)
    have tail := tailEstimate h5 no primes (fun r hr h2 => factorBudget primes sep hled hr h2)
    rw [List.toFinset_card_of_nodup s.2.2.1] at tail
    have product (q : ℕ) (hq : q ∈ R) : (1 + 1/(q:ℚ)) * q = (q:ℚ)+1 := by
      have pos : (0:ℚ)<q := by exact_mod_cast (s.1 q hq).1.pos
      field_simp
    have ident : (∏ q ∈ R, (1+1/(q:ℚ))) * ∏ q ∈ R,(q:ℚ) = ∏ q ∈ R,((q:ℚ)+1) := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl product
    have ppos : (0:ℚ) < ∏ q ∈ R, (q:ℚ) := Finset.prod_pos (fun q hq => by exact_mod_cast (s.1 q hq).1.pos)
    have near := (Nat.cast_le (α:=ℚ)).mpr s.2.2.2.2.2.2.2.2
    push_cast at near
    rw [←ident] at near
    have near' : 2^256*(A:ℚ) ≤ (2^256+1)*(B:ℚ)*∏ q ∈ R,(1+1/(q:ℚ)) := by
      apply le_of_mul_le_mul_right _ ppos
      norm_num [mul_assoc] at near ⊢
      exact near
    have contradicts : (2^256+1)*(B:ℚ)*(weight U^O.length*(((U:ℚ)+1)/((U:ℚ)-3))) < 2^256*(A:ℚ) := by
      have hu : (5:ℚ) ≤ U := by exact_mod_cast h5
      have ht := (Nat.cast_lt (α:=ℚ)).mpr hn
      push_cast [Nat.cast_sub (by omega : 1 ≤ U), Nat.cast_sub (by omega : 3 ≤ U)] at ht
      unfold weight
      rw [div_pow]
      field_simp [show (0:ℚ) < U-1 by linarith, show (0:ℚ) < U-3 by linarith]
      rw [pow_succ] at ht
      nlinarith only [ht]
    exact (not_lt_of_ge (near'.trans (mul_le_mul_of_nonneg_left tail (by positivity)))) contradicts

  have within {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ} (s : Feasible R O N A B)
      (hp : p ∈ R) : B / (A-B) < p := by
    have prpos : 0 < ∏ q ∈ R.erase p,q := Finset.prod_pos (fun q h => (s.1 q (Finset.mem_of_mem_erase h)).1.pos)
    have cheap : (∏ q ∈ R.erase p,q) ≤ ∏ q ∈ R.erase p,(q+1) :=
      Finset.prod_le_prod (fun q _ => Nat.zero_le _) (fun q _ => Nat.le_succ q)
    have large := s.2.2.2.2.2.2.2.1
    rw [← Finset.mul_prod_erase R (fun q : ℕ => q+1) hp, ← Finset.mul_prod_erase R (fun q : ℕ => q) hp] at large
    have step : B*(p+1) < A*p := by
      have st : B*(p+1)*(∏ q ∈ R.erase p,q) < A*p*(∏ q ∈ R.erase p,q) :=
        (Nat.mul_le_mul_left (B*(p+1)) cheap).trans_lt (by simpa only [mul_assoc] using large)
      exact Nat.lt_of_mul_lt_mul_right st
    have pos : 0 < A-B := by
      by_contra! h
      have e : A ≤ B := by omega
      nlinarith only [step,Nat.mul_le_mul_right p e]
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.mul_sub,Nat.lt_sub_iff_add_lt]
    nlinarith only [step]

  let properFactor (p f : ℕ) : Bool := decide (1 < f ∧ f < p) && (p%f == 0)

  have noFactor {p : ℕ} (hp : p.Prime) (f : ℕ) : properFactor p f = false := by
    cases h : properFactor p f with
    | false => rfl
    | true =>
      simp only [properFactor,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with eq|eq <;> obtain ⟨low,high⟩ := h.1 <;> omega

  let knownComposite (n : ℕ) : Bool := properFactor n (divisor n)

  let jump (p : ℕ) : ℕ :=
    if knownComposite (2*p-1) then
      if knownComposite (4*p-1) then
        if knownComposite (6*p-1) then 4 else 3
      else 2
    else 1

  have next_dyadic {R : Finset ℕ} {O F : List ℕ} {N t p i d : ℕ}
      (s : Feasible R O N (3*O.prod) (2^t)) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q)
      (hf : (d,F) ∈ splits O) (eq : p+1=2^i*d) :
      Feasible (R.erase p) (p::F.reverse) (p+1) (3*(p::F.reverse).prod) (2^(t+((p+1)/d).log2)) := by
    have x := next_state s hp least hf eq
    have dd : 0 < d := by
      by_contra! h
      have hz : d=0 := by omega
      simp [hz] at eq
    have eqi : ((p+1)/d).log2 = i := by rw [eq,Nat.mul_div_cancel _ dd, Nat.log2_two_pow]
    rw [eqi]
    have perm : (p::F).Perm (p::F.reverse) := List.Perm.cons p (List.reverse_perm F).symm
    have prodEq := perm.prod_eq
    have scaleA : 3*O.prod*p = d*(3*(p::F.reverse).prod) := by
      rw [←prodEq,(split_resources hf).2,List.prod_cons]; ring
    have scaleB : 2^t*(p+1)=d*2^(t+i) := by rw [eq,pow_add]; ring
    refine ⟨x.1,fun q h => x.2.1 q (perm.mem_iff.mpr h), perm.nodup_iff.mp x.2.2.1,
      fun q h => x.2.2.2.1 q (perm.mem_iff.mpr h),x.2.2.2.2.1,x.2.2.2.2.2.1,?_,?_,?_⟩
    · simpa only [←prodEq] using x.2.2.2.2.2.2.1
    · have h := x.2.2.2.2.2.2.2.1
      rw [scaleA,scaleB,mul_assoc,mul_assoc] at h
      exact Nat.lt_of_mul_lt_mul_left h
    · have h := x.2.2.2.2.2.2.2.2
      rw [scaleA,scaleB] at h
      apply Nat.le_of_mul_le_mul_left (c:=d) _ dd
      simpa only [mul_assoc,mul_left_comm,mul_comm] using h

  let Dead (N t : ℕ) (O : List ℕ) : Prop := ∀ R : Finset ℕ, ¬ Feasible R O N (3*O.prod) (2^t)

  have shape_no_internal {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ}
      (s : Feasible R O N A B) (hp : p ∈ R) (no : ∀ q ∈ R, ¬ q ∣ p+1) :
      ∃ i d F, 1 ≤ i ∧ (d,F) ∈ splits O ∧ p+1 = 2^i*d := by
    obtain ⟨i,d,hd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (Nat.succ_ne_zero _) 2 (by decide)
    have pr := (s.1 p hp).1
    have pgt := (s.1 p hp).2
    have evenSucc : 2 ∣ p+1 := by rcases pr.eq_two_or_odd with h|h <;> omega
    have ipos : 1 ≤ i := by
      by_contra! hz
      have : i=0 := by omega
      rw [this,pow_zero,one_mul] at eq
      exact hd (eq ▸ evenSucc)
    have cop : d.Coprime (∏ q ∈ R,q) := Nat.coprime_prod_right_iff.mpr (fun q hq => by
      refine ((s.1 q hq).1.coprime_iff_not_dvd.mpr ?_).symm
      intro h
      have hdvd : q ∣ p+1 := eq ▸ h.trans (dvd_mul_left _ _)
      exact no q hq hdvd)
    obtain ⟨a,ledger⟩ := s.2.2.2.2.2.2.1
    have dd : d ∣ 2^a*O.prod*(∏ q ∈ R,q) :=
      (show d ∣ p+1 by rw [eq]; exact dvd_mul_left _ _).trans
        ((Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp).trans ledger)
    have copTwo : d.Coprime (2^a) := (Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.pow_right a
    obtain ⟨F,hF⟩ := split_of_dvd O s.2.1 d (copTwo.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right dd))
    exact ⟨i,d,F,ipos,hF,eq⟩

  have weight_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ weight p := by
    have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
    unfold weight
    rw [le_div_iff₀ (by linarith)]
    linarith

  have jump_pos (p : ℕ) : 1 ≤ jump p := by
    unfold jump
    repeat' split
    all_goals decide

  have jump_excludes (p j : ℕ) (hj : 1 ≤ j) (lt : j < jump p) :
      ¬ (2*j*p-1).Prime := by
    intro prime
    have bad (n : ℕ) (h : knownComposite n = true) : ¬n.Prime := fun hp =>
      Bool.false_ne_true ((noFactor hp _).symm.trans h)
    by_cases a : knownComposite (2*p-1) = true
    · by_cases b : knownComposite (4*p-1) = true
      · by_cases c : knownComposite (6*p-1) = true
        · simp [jump,a,b,c] at lt
          rcases (by omega : j=1 ∨ j=2 ∨ j=3) with rfl|rfl|rfl
          · exact bad _ a prime
          · exact bad _ b prime
          · exact bad _ c prime
        · simp [jump,a,b,c] at lt
          rcases (by omega : j=1 ∨ j=2) with rfl|rfl
          · exact bad _ a prime
          · exact bad _ b prime
      · simp [jump,a,b] at lt
        obtain rfl : j=1 := by omega
        exact bad _ a prime
    · simp [jump,a] at lt
      omega

  have edge_floor {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (rgt : 3<r) (qgt : 3<q)
      (hd : r ∣ q+1) : 2*jump r*r-1 ≤ q := by
    obtain ⟨m,hm⟩ := hd
    have evenQ : 2 ∣ q+1 := by rcases hq.eq_two_or_odd with h|h <;> omega
    have oddR : ¬2 ∣ r := by rcases hr.eq_two_or_odd with h|h <;> omega
    obtain ⟨j,hj⟩ := (Nat.prime_two.dvd_mul.mp (hm ▸ evenQ)).resolve_left oddR
    have eq : q+1=2*j*r := by rw [hm,hj]; ring
    have pos : 1 ≤ j := by
      by_contra! h
      obtain rfl : j=0 := by omega
      simp at eq
    have bound : jump r ≤ j := by
      by_contra! hjump
      exact jump_excludes r j pos hjump ((show 2*j*r-1=q by omega).symm ▸ hq)
    have scaled := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 bound)
    omega

  let chainWeight (p : ℕ) : ℚ := (1+1/(p:ℚ))*weight (2*jump p*p-1)

  have jump_floor {p : ℕ} (hp : 2 ≤ p) : 2*p-1 ≤ 2*jump p*p-1 := by
    have h := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 (jump_pos p))
    omega

  have chain_le {p : ℕ} (hp : 2 ≤ p) : chainWeight p ≤ weight p := by
    have hf := jump_floor hp
    have floor : 2 ≤ 2*p-1 := by omega
    have hw := B_anti floor hf
    have nn : (0:ℚ) ≤ 1+1/(p:ℚ) := by positivity
    have pos : (2:ℚ) ≤ p := by exact_mod_cast hp
    unfold chainWeight
    calc
      _ ≤ (1+1/(p:ℚ))*weight (2*p-1) := mul_le_mul_of_nonneg_left hw nn
      _ = weight p := by
        unfold weight
        push_cast [Nat.cast_sub (by omega : 1≤2*p)]
        have u : (p:ℚ) ≠ 0 := by linarith
        have frac : (1:ℚ)+1/p = ((p:ℚ)+1)/p := by
          apply (eq_div_iff u).2
          rw [add_mul,one_mul,div_mul_cancel₀ _ u]
        rw [frac,div_mul_div_comm]
        apply (div_eq_div_iff (mul_ne_zero u (by linarith)) (by linarith)).2
        ring

  have chain_base {p : ℕ} (hp : 2 ≤ p) : 1+1/(p:ℚ) ≤ chainWeight p := by
    have h := jump_floor hp
    have w := weight_one (show 2 ≤ 2*jump p*p-1 by omega)
    exact le_mul_of_one_le_right (by positivity) w

  have chain_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ chainWeight p :=
    (le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/(p:ℚ))).trans (chain_base hp)

  have chain_step {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (qgt : 3<q)
      (pgt : 3<p) (hd : q ∣ p+1) : (1+1/(q:ℚ))*chainWeight p ≤ chainWeight q := by
    have lo := edge_floor hq hp qgt pgt hd
    have elementary := jump_floor hq.two_le
    exact mul_le_mul_of_nonneg_left ((chain_le hp.two_le).trans (B_anti (by omega) lo)) (by positivity)

  have chain_ratio {p : ℕ} (hp : 2 ≤ p) :
      chainWeight p = ((jump p * (p+1) : ℕ) : ℚ) / ((jump p*p-1 : ℕ) : ℚ) := by
    have j := jump_pos p
    have jp : 2 ≤ jump p*p := (Nat.le_mul_of_pos_left p j).trans' hp
    have hh : (2:ℚ) ≤ p := by exact_mod_cast hp
    have jj : (1:ℚ) ≤ jump p := by exact_mod_cast j
    have hhj : (2:ℚ) ≤ (jump p:ℚ)*p := by exact_mod_cast jp
    unfold chainWeight weight
    rw [Nat.mul_assoc 2 (jump p) p]
    push_cast [Nat.cast_sub (by omega : 1≤2*(jump p*p)),Nat.cast_sub (by omega : 1≤jump p*p)]
    have u : (p:ℚ) ≠ 0 := by linarith
    have frac : (1:ℚ)+1/p = ((p:ℚ)+1)/p := by
      apply (eq_div_iff u).2
      rw [add_mul,one_mul,div_mul_cancel₀ _ u]
    rw [frac,div_mul_div_comm]
    apply (div_eq_div_iff (mul_ne_zero u (by linarith)) (by linarith)).2
    ring

  have roots_bound {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
      (s : Feasible R O N A B) (high : 5 ≤ H) (C : Finset ℕ)
      (cp : ∀ p ∈ C, 2 ≤ p)
      (cover : ∀ p ∈ R, p < H → (∀ q ∈ R, ¬q ∣ p+1) → p ∈ C) :
      ∏ q ∈ R, (1+1/(q:ℚ)) ≤
        (∏ q ∈ C, chainWeight q) * (weight H ^ O.length * (((H:ℚ)+1)/((H:ℚ)-3))) := by
    classical
    let F := O.toFinset
    have ids : (∏ q ∈ F,q) = O.prod := by rw [List.prod_toFinset _ s.2.2.1,List.map_id']
    obtain ⟨a,hled⟩ := s.2.2.2.2.2.2.1
    rw [←ids] at hled
    have pr (p : ℕ) (hp : p ∈ R) := (s.1 p hp).1
    have ps : ∀ q ∈ R ∪ F, q.Prime := fun q hq =>
      (Finset.mem_union.mp hq).elim (pr q) (fun h => s.2.1 q (List.mem_toFinset.mp h))
    have sep : Disjoint R F := Finset.disjoint_left.mpr (fun q hR hF => s.2.2.2.1 q (List.mem_toFinset.mp hF) hR)
    have budget (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) := factorBudget ps sep hled hr h2
    have demand {q r : ℕ} (hd : r ∣ q+1) (hr : r.Prime) : 1 ≤ (q+1).factorization r :=
      hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
    have info {p r : ℕ} (hp : p ∈ R) (hr : r.Prime) (h2 : r ≠ 2) (hd : r ∣ p+1) :
        r ∈ R ∪ F ∧ 2*r ≤ p+1 := by
      have d := demand hd hr
      have le := Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization r) (fun q _ => Nat.zero_le _) hp
      have b := budget r hr h2
      exact ⟨by by_contra h; rw [if_neg h] at b; omega,
        two_mul_le hr h2 (pr p hp) (by have := (s.1 p hp).2; omega) hd⟩
    have unique {p q r : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hr : r.Prime) (h2 : r ≠ 2)
        (hd : r ∣ p+1) (he : r ∣ q+1) : p=q := by
      by_contra ne
      have dp := demand hd hr
      have dq := demand he hr
      have pair : ({p,q} : Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
      have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => (z+1).factorization r) pair (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair ne] at le
      have b := budget r hr h2
      rw [if_pos (info hp hr h2 hd).1] at b
      omega
    obtain ⟨g,hg⟩ := exists_child F
    have internal {p : ℕ} (h : g p ∈ R) : g p ≠ 1 := fun eq => (pr _ h).ne_one eq
    have inc {p : ℕ} (hp : p ∈ R) (h : g p ∈ R) : 2*g p ≤ p+1 := by
      obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 (internal h)
      exact (info hp hr h2 (hg p).1).2
    have paths := path_bound g chainWeight R.card R rfl (fun q hq => (pr q hq).pos)
      (fun p hp h => by have := inc hp h; have := (pr _ h).two_le; omega)
      (fun p hp q hq h eq => by
        obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 (internal h)
        exact unique hp hq hr h2 (hg p).1 (eq ▸ (hg q).1))
      (fun p hp => chain_base (pr p hp).two_le)
      (fun p hp h => chain_step (pr _ h) (pr p hp) (s.1 _ h).2 (s.1 p hp).2 (hg p).1)
    let T := R.filter (fun p => g p ∉ R)
    have term {p : ℕ} (hp : p ∈ T) : ∀ q ∈ R, ¬q ∣ p+1 := by
      obtain ⟨hR,hn⟩ := Finset.mem_filter.mp hp
      have eq : g p = 1 := by
        by_contra h
        obtain ⟨hr,h2,notF⟩ := (hg p).2.2.1 h
        exact notF ((Finset.mem_union.mp (info hR hr h2 (hg p).1).1).resolve_left hn)
      intro q hq hd
      exact s.2.2.2.1 q (List.mem_toFinset.mp ((hg p).2.1 eq q (pr q hq) (by have := (s.1 q hq).2; omega) hd)) hq
    let small := T.filter (fun p => p < H)
    let big := T.filter (fun p => ¬p < H)
    have bigR {p : ℕ} (hp : p ∈ big) : p ∈ R := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    have bigH {p : ℕ} (hp : p ∈ big) : H ≤ p := Nat.le_of_not_gt (Finset.mem_filter.mp hp).2
    have sm : small ⊆ C := fun p hp => cover p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      (Finset.mem_filter.mp hp).2 (term (Finset.mem_filter.mp hp).1)
    have sml : ∏ p ∈ small, chainWeight p ≤ ∏ p ∈ C, chainWeight p := by
      apply Finset.prod_le_prod_of_subset_of_one_le sm
      · intro p hp; exact zero_le_one.trans (chain_one (cp p (sm hp)))
      · intro p hp _; exact chain_one (cp p hp)
    obtain ⟨f,hf⟩ := exists_child ∅
    let V := big.filter (fun p => f p ≠ 1)
    let M := big.filter (fun p => ¬f p ≠ 1)
    have cV : V.card ≤ F.card := Finset.card_le_card_of_injOn f (by
      intro p hp
      obtain ⟨hb,hne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hr,h2,_⟩ := (hf p).2.2.1 hne
      exact (Finset.mem_union.mp (info (bigR hb) hr h2 (hf p).1).1).resolve_left
        (fun hR => term (Finset.mem_filter.mp hb).1 _ hR (hf p).1)) (by
      intro p hp q hq eq
      obtain ⟨hr,h2,_⟩ := (hf p).2.2.1 (Finset.mem_filter.mp hp).2
      exact unique (bigR (Finset.mem_filter.mp hp).1) (bigR (Finset.mem_filter.mp hq).1)
        hr h2 (hf p).1 (eq ▸ (hf q).1))
    have hV : ∏ p ∈ V, weight p ≤ weight H ^ V.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod
      · intro p hp; exact B_nonneg (pr _ (bigR (Finset.mem_filter.mp hp).1)).pos
      · intro p hp; exact B_anti (by omega) (bigH (Finset.mem_filter.mp hp).1)
    have form (q : ℕ) (hq : q ∈ M) : ∃ k, q+1=2^k := by
      apply two_pow_of_no_odd_prime
      intro c hc h2 hd
      exact Finset.notMem_empty c ((hf q).2.1 (not_not.mp (Finset.mem_filter.mp hq).2) c hc h2 hd)
    have hM : ∏ p ∈ M, weight p ≤ ((H:ℚ)+1)/((H:ℚ)-3) := by
      apply tail_bound _ _ H rfl (by omega) (fun q h => bigH (Finset.mem_filter.mp h).1)
      intro p hp q hq lt
      obtain ⟨i,hi⟩ := form p hp
      obtain ⟨j,hj⟩ := form q hq
      have hij : i < j := by by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hij)
      rw [pow_succ] at this
      omega
    have one := weight_one (show 2 ≤ H by omega)
    have nnM : 0 ≤ ∏ p ∈ M, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (bigR (Finset.mem_filter.mp hp).1)).pos)
    have nnB : 0 ≤ ∏ p ∈ big, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (bigR hp)).pos)
    have cV' : V.card ≤ O.length := cV.trans_eq (List.toFinset_card_of_nodup s.2.2.1)
    have bigBound : ∏ p ∈ big, weight p ≤ weight H^O.length * (((H:ℚ)+1)/((H:ℚ)-3)) := by
      rw [←Finset.prod_filter_mul_prod_filter_not big (fun p => f p ≠ 1) weight]
      exact mul_le_mul (hV.trans (pow_le_pow_right₀ one cV')) hM nnM (pow_nonneg (zero_le_one.trans one) _)
    have partialBig : (∏ p ∈ big, chainWeight p) ≤ ∏ p ∈ big, weight p :=
      Finset.prod_le_prod (fun p hp => zero_le_one.trans (chain_one (pr p (bigR hp)).two_le))
        (fun p hp => chain_le (pr p (bigR hp)).two_le)
    calc
      _ ≤ ∏ p ∈ T, chainWeight p := paths
      _ = (∏ p ∈ small, chainWeight p) * ∏ p ∈ big, chainWeight p :=
        (Finset.prod_filter_mul_prod_filter_not T (fun p => p < H) chainWeight).symm
      _ ≤ _ := mul_le_mul sml (partialBig.trans bigBound)
        (Finset.prod_nonneg (fun p hp => zero_le_one.trans (chain_one (pr p (bigR hp)).two_le)))
        (Finset.prod_nonneg (fun p hp => zero_le_one.trans (chain_one (cp p hp))))

  let Entry := ℕ × ℕ × List ℕ × ℕ

  let gather (f : ℕ → List ℕ → Option (List Entry)) (H : ℕ) (O : List ℕ) : ℕ → List ℕ → Option (List Entry) :=
    List.rec (motive := fun _ : List ℕ => ℕ → List ℕ → Option (List Entry)) f
      (fun c _ recur d kept => do
        let left ← recur d (c::kept)
        if H < 2*(c*d) then return left
        let right ← recur (c*d) kept
        return left ++ right) O

  have gather_step (f : ℕ → List ℕ → Option (List Entry)) (H c : ℕ) (cs : List ℕ) (d : ℕ) (kept : List ℕ) :
      gather f H (c::cs) d kept = (do
        let left ← gather f H cs d (c::kept)
        if H < 2*(c*d) then return left
        let right ← gather f H cs (c*d) kept
        return left ++ right) := rfl

  have gather_sound {f : ℕ → List ℕ → Option (List Entry)} {H : ℕ} :
      ∀ {O : List ℕ} {d w : ℕ} {F kept : List ℕ} {xs : List Entry}, (∀ c ∈ O, 0 < c) →
        (w,F) ∈ splits O → 2*(d*w) ≤ H → gather f H O d kept = some xs →
        ∃ ys, f (d*w) (F.reverse ++ kept) = some ys ∧ ∀ e ∈ ys, e ∈ xs := by
    let rec recurse_gather_sound {f : ℕ → List ℕ → Option (List Entry)} {H : ℕ} :
        ∀ {O : List ℕ} {d w : ℕ} {F kept : List ℕ} {xs : List Entry}, (∀ c ∈ O, 0 < c) →
          (w,F) ∈ splits O → 2*(d*w) ≤ H → gather f H O d kept = some xs →
          ∃ ys, f (d*w) (F.reverse ++ kept) = some ys ∧ ∀ e ∈ ys, e ∈ xs
      | [],d,_,_,kept,xs,_,h,_,yes => by
        simp only [splits,List.mem_singleton,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        exact ⟨xs,by simpa [gather] using yes,fun _ h => h⟩
      | c::cs,d,_,_,kept,xs,pos,h,le,yes => by
        have ps : ∀ z ∈ cs, 0 < z := fun z hz => pos z (List.mem_cons_of_mem c hz)
        cases el : gather f H cs d (c::kept) with
        | none => simp [gather_step,el] at yes
        | some left =>
          have lsub : ∀ e ∈ left, e ∈ xs := by
            by_cases cut : H < 2*(c*d)
            · simp [gather_step,el,cut] at yes
              exact fun e he => yes ▸ he
            · cases er : gather f H cs (c*d) kept with
              | none => simp [gather_step,el,cut,er] at yes
              | some right =>
                simp [gather_step,el,cut,er] at yes
                exact fun e he => yes ▸ List.mem_append_left _ he
          rcases List.mem_append.mp h with h|h
          · obtain ⟨⟨v,W⟩,hw,e⟩ := List.mem_map.mp h
            cases e
            obtain ⟨ys,ey,sub⟩ := recurse_gather_sound ps hw le el
            exact ⟨ys,by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ey,
              fun e he => lsub e (sub e he)⟩
          · obtain ⟨⟨v,W⟩,hw,e⟩ := List.mem_map.mp h
            cases e
            have hv : 0 < v := by
              have rhs : cs.prod = v*W.prod := (split_resources hw).2
              apply Nat.pos_of_ne_zero
              intro hz
              exact (Nat.ne_of_gt (List.prod_pos ps)) (rhs.trans (by rw [hz,zero_mul]))
            have eq : d*(c*v)=(c*d)*v := by ring
            rw [eq] at le ⊢
            have low : 2*(c*d) ≤ H := (Nat.le_mul_of_pos_right _ hv).trans (by simpa only [mul_assoc] using le)
            cases er : gather f H cs (c*d) kept with
            | none => simp [gather_step,el,er,not_lt_of_ge low] at yes
            | some right =>
              simp [gather_step,el,er,not_lt_of_ge low] at yes
              obtain ⟨ys,ey,sub⟩ := recurse_gather_sound ps hw le er
              exact ⟨ys,ey,fun z hz => yes ▸ List.mem_append_right _ (sub z hz)⟩
    exact @recurse_gather_sound f H

  have gather_agree {f : ℕ → List ℕ → Option (List Entry)} (H : ℕ)
      (leaf : ∀ w kept xs, f w kept = some xs → ∀ e ∈ xs, e.2.2.2 = jump e.1) :
      ∀ O d kept xs, gather f H O d kept = some xs → ∀ e ∈ xs, e.2.2.2 = jump e.1 := by
    let rec recurse_gather_agree {f : ℕ → List ℕ → Option (List Entry)} (H : ℕ)
        (leaf : ∀ w kept xs, f w kept = some xs → ∀ e ∈ xs, e.2.2.2 = jump e.1) :
        ∀ O d kept xs, gather f H O d kept = some xs → ∀ e ∈ xs, e.2.2.2 = jump e.1
      | [],d,kept,xs,yes => leaf d kept xs yes
      | c::cs,d,kept,xs,yes => by
        intro e he
        cases el : gather f H cs d (c::kept) with
        | none => simp [gather_step,el] at yes
        | some l =>
          by_cases small : H < 2*(c*d)
          · simp [gather_step,el,small] at yes
            exact recurse_gather_agree H leaf cs d (c::kept) l el e (yes.symm ▸ he)
          · cases er : gather f H cs (c*d) kept with
            | none => simp [gather_step,el,small,er] at yes
            | some r =>
              simp [gather_step,el,small,er] at yes
              rw [←yes] at he
              exact (List.mem_append.mp he).elim (recurse_gather_agree H leaf cs d (c::kept) l el e)
                (recurse_gather_agree H leaf cs (c*d) kept r er e)
    exact @recurse_gather_agree f H leaf

  have weight_list (qs : List ℕ) (ok : ∀ q ∈ qs, 2 ≤ q) :
      (∏ q ∈ qs.toFinset, chainWeight q) ≤ (qs.map chainWeight).prod := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      have hq := chain_one (ok q (by simp))
      have rest := ih (fun z hz => ok z (List.mem_cons_of_mem q hz))
      have pos : 0 ≤ (qs.map chainWeight).prod := List.prod_nonneg (fun z hz => by
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
        exact zero_le_one.trans (chain_one (ok x (List.mem_cons_of_mem q hx))))
      by_cases present : q ∈ qs.toFinset
      · simp only [List.toFinset_cons, Finset.insert_eq_of_mem present,List.map_cons,List.prod_cons]
        exact rest.trans (le_mul_of_one_le_left pos hq)
      · simp only [List.toFinset_cons, Finset.prod_insert present,List.map_cons,List.prod_cons]
        exact mul_le_mul_of_nonneg_left rest (zero_le_one.trans hq)

  have weight_quotient (qs : List ℕ) (ok : ∀ q ∈ qs, 2 ≤ q) :
      (qs.map chainWeight).prod =
        (((qs.map (fun q => jump q*(q+1))).prod : ℕ) : ℚ) / (((qs.map (fun q => jump q*q-1)).prod : ℕ) : ℚ) := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      have hp := ok q (by simp)
      have rest := ih (fun z hz => ok z (List.mem_cons_of_mem q hz))
      simp only [List.map_cons,List.prod_cons,rest,chain_ratio hp,Nat.cast_mul]
      rw [div_mul_div_comm]

  have reach_numbers {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
      (s : Feasible R O N A B) (high : 5 ≤ H) (qs : List ℕ) (cp : ∀ q ∈ qs, 2 ≤ q)
      (cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → q ∈ qs) :
      (2^256*A*(H-1)^O.length*(H-3))*(qs.map (fun q => jump q*q-1)).prod ≤
      ((2^256+1)*B*(H+1)^(O.length+1))*(qs.map (fun q => jump q*(q+1))).prod := by
    classical
    have rtail := roots_bound s high qs.toFinset (fun q hq => cp q (List.mem_toFinset.mp hq))
      (fun q hq hh hn => List.mem_toFinset.mpr (cover q hq hh hn))
    have hH : (5:ℚ) ≤ H := by exact_mod_cast high
    have nonneg : 0 ≤ weight H ^ O.length * (((H:ℚ)+1)/((H:ℚ)-3)) :=
      mul_nonneg (pow_nonneg (zero_le_one.trans (weight_one (by omega))) _) (div_nonneg (by linarith) (by linarith))
    have tail := rtail.trans (mul_le_mul_of_nonneg_right (weight_list qs cp) nonneg)
    have product (q : ℕ) (hq : q ∈ R) : (1+1/(q:ℚ))*q=(q:ℚ)+1 := by
      have : (0:ℚ)<q := by exact_mod_cast (s.1 q hq).1.pos
      field_simp
    have prodR : (∏ q ∈ R,(1+1/(q:ℚ))) * ∏ q ∈ R,(q:ℚ) = ∏ q ∈ R,((q:ℚ)+1) := by
      rw [←Finset.prod_mul_distrib]; exact Finset.prod_congr rfl product
    have posR : (0:ℚ) < ∏ q ∈ R,(q:ℚ) := Finset.prod_pos (fun q hq => by exact_mod_cast (s.1 q hq).1.pos)
    have near := (Nat.cast_le (α:=ℚ)).mpr s.2.2.2.2.2.2.2.2
    push_cast at near
    rw [←prodR] at near
    have near' : 2^256*(A:ℚ) ≤ (2^256+1)*(B:ℚ)*∏ q ∈ R,(1+1/(q:ℚ)) := by
      apply le_of_mul_le_mul_right _ posR
      norm_num [mul_assoc] at near ⊢
      exact near
    have total := near'.trans (mul_le_mul_of_nonneg_left tail (by positivity))
    have dp : 0 < (qs.map (fun q => jump q*q-1)).prod := List.prod_pos (fun z hz => by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      have hpos := (Nat.le_mul_of_pos_left x (jump_pos x)).trans' (cp x hx)
      omega)
    let num := (qs.map (fun q => jump q*(q+1))).prod
    let den := (qs.map (fun q => jump q*q-1)).prod
    have dpos : (0:ℚ) < den := by exact_mod_cast dp
    have h1 : (0:ℚ) < (H:ℚ)-1 := by linarith
    have h3 : (0:ℚ) < (H:ℚ)-3 := by linarith
    rw [weight_quotient qs cp] at total
    change 2^256*(A:ℚ) ≤ (2^256+1)*(B:ℚ)*((num:ℚ)/den*(weight H^O.length*(((H:ℚ)+1)/((H:ℚ)-3)))) at total
    unfold weight at total
    rw [div_pow] at total
    field_simp [ne_of_gt dpos,ne_of_gt h1,ne_of_gt h3] at total
    change 2^256*A*(H-1)^O.length*(H-3)*den ≤ (2^256+1)*B*(H+1)^(O.length+1)*num
    apply (Nat.cast_le (α:=ℚ)).mp
    push_cast [Nat.cast_sub (by omega : 1 ≤ H),Nat.cast_sub (by omega : 3 ≤ H)]
    rw [pow_succ ((H:ℚ)+1)]
    linarith only [total]

  let descending (a b : Entry) : Prop := b.1 ≤ a.1

  letI : DecidableRel descending := fun a b => Nat.decLe b.1 a.1

  letI : Std.Total descending := ⟨fun a b => Nat.le_total b.1 a.1⟩

  letI : IsTrans Entry descending := ⟨fun _ _ _ ab bc => Nat.le_trans bc ab⟩

  let sweep (test : Entry → Bool) (U : ℕ) (xs : List Entry) : ℕ → ℕ → Bool :=
    List.rec (motive := fun _ : List Entry => ℕ → ℕ → Bool) (fun _ _ => true)
      (fun e _ recur X Y =>
        let X' := X*(e.2.2.2*e.1-1)
        let Y' := Y*(e.2.2.2*(e.1+1))
        (decide (U ≤ e.1) || decide (Y' < X') || test e) && recur X' Y') xs

  let lowerProd (xs : List Entry) := (xs.map (fun z => z.2.2.2*z.1-1)).prod

  let upperProd (xs : List Entry) := (xs.map (fun z => z.2.2.2*(z.1+1))).prod

  have sweep_find {test : Entry → Bool} {U : ℕ} {e : Entry} (hi : e.1 < U) :
      ∀ {xs X Y}, e ∈ xs → (∀ a b, xs = a ++ e::b →
        X*lowerProd (e::a) ≤ Y*upperProd (e::a)) → sweep test U xs X Y = true → test e = true := by
    let rec recurse_sweep_find {test : Entry → Bool} {U : ℕ} {e : Entry} (hi : e.1 < U) :
        ∀ {xs X Y}, e ∈ xs → (∀ a b, xs = a ++ e::b →
          X*lowerProd (e::a) ≤ Y*upperProd (e::a)) → sweep test U xs X Y = true → test e = true
      | [],_,_,h,_,_ => by simp at h
      | z::zs,X,Y,mem,bound,yes => by
        simp only [sweep,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at yes
        rcases List.mem_cons.mp mem with eq|inTail
        · subst z
          have ok := bound [] zs rfl
          simp only [lowerProd,upperProd,List.map_cons,List.prod_cons,List.map_nil,List.prod_nil,mul_one] at ok
          exact yes.1.resolve_left (fun bad => bad.elim (not_le_of_gt hi) (not_lt_of_ge ok))
        · apply recurse_sweep_find hi inTail _ yes.2
          intro a b eq
          have lend := bound (z::a) b (by simpa only [List.cons_append,List.cons.injEq,true_and] using eq)
          simpa only [lowerProd,upperProd,List.map_cons,List.prod_cons,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using lend
    exact @recurse_sweep_find test U e hi

  have sorted_reach {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
      (s : Feasible R O N A B) (high : 5 ≤ H) (e : Entry) (low : 2 ≤ e.1)
      (cs : List Entry) (agree : ∀ z ∈ cs, z.2.2.2=jump z.1) (cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) →
        e.1 ≤ q ∧ ∃ z ∈ cs, z.1=q) :
      ∀ a b, cs.insertionSort descending = a ++ e::b →
        (2^256*A*(H-1)^O.length*(H-3))*lowerProd (e::a) ≤
        ((2^256+1)*B*(H+1)^(O.length+1))*upperProd (e::a) := by
    intro a b eq
    have sorted := List.pairwise_insertionSort descending cs
    rw [eq] at sorted
    obtain ⟨_,right,cross⟩ := List.pairwise_append.mp sorted
    have pa : ∀ z ∈ a, e.1 ≤ z.1 := fun z hz => cross z hz e (by simp)
    have rightOrder := (List.pairwise_cons.mp right).1
    let qs := (e::a).map (fun (e : Entry) => e.1)
    have qlow : ∀ q ∈ qs, 2 ≤ q := by
      intro q hq
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
      rcases List.mem_cons.mp hz with rfl|rest
      · exact low
      · exact low.trans (pa _ rest)
    have qc : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → q ∈ qs := by
      intro q hq hh hn
      obtain ⟨le,z,hz,eqz⟩ := cover q hq hh hn
      have hz' := (List.perm_insertionSort descending cs).mem_iff.mpr hz
      rw [eq] at hz'
      rcases List.mem_append.mp hz' with first|rest
      · exact List.mem_map.mpr ⟨z,List.mem_cons_of_mem _ first,eqz⟩
      rcases List.mem_cons.mp rest with he|last
      · exact List.mem_map.mpr ⟨e,by simp,he ▸ eqz⟩
      · have zle := rightOrder z last
        exact List.mem_map.mpr ⟨e,by simp,le_antisymm le (eqz ▸ zle)⟩
    have correct (z : Entry) (hz : z ∈ e::a) : z.2.2.2=jump z.1 := by
      apply agree z
      apply (List.perm_insertionSort descending cs).mem_iff.mp
      rw [eq]
      rcases List.mem_cons.mp hz with hz|hz
      · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl hz))
      · exact List.mem_append_left _ hz
    have minus : ((e::a).map (fun z => z.2.2.2*z.1-1)) = (e::a).map (fun z => jump z.1*z.1-1) :=
      List.map_congr_left (fun z hz => by rw [correct z hz])
    have plus : ((e::a).map (fun z => z.2.2.2*(z.1+1))) = (e::a).map (fun z => jump z.1*(z.1+1)) :=
      List.map_congr_left (fun z hz => by rw [correct z hz])
    have h := reach_numbers s high qs qlow qc
    simp only [lowerProd,upperProd,minus,plus]
    simpa only [qs,List.map_map,Function.comp_def] using h

  let dynamicAccept (witness : ℕ → ℕ) (p : ℕ) : Bool :=
    !(knownComposite p || properFactor p (witness p))

  have prime_accept (wit : ℕ → ℕ) {p : ℕ} (hp : p.Prime) : dynamicAccept wit p = true := by
    simp [dynamicAccept, knownComposite, noFactor hp]

  let dynamicEntries (wit : ℕ → ℕ) (w L H : ℕ) (kept : List ℕ) : List Entry :=
    let ps := (List.range ((H / w).log2)).map (fun j => 2^(j+1)*w-1)
    (ps.filter (fun p => decide (L ≤ p ∧ p < H) && (decide (547 < p) || decide (p ∉ fixed)) && dynamicAccept wit p)).map
      (fun p => ⟨p,w,kept,jump p⟩)

  have dynamicEntries_complete (wit : ℕ → ℕ) {w L H p i : ℕ} (kept : List ℕ)
      (ip : 1 ≤ i) (eq : p+1=2^i*w) (hp : p.Prime) (lo : L ≤ p) (hi : p < H) (nf : p ∉ fixed) :
      (⟨p,w,kept,jump p⟩ : Entry) ∈ dynamicEntries wit w L H kept := by
    have pos : 0 < w := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at eq
    have pw : 2^i ≤ H/w := (Nat.le_div_iff_mul_le pos).mpr (by omega)
    have nz : H/w ≠ 0 := Nat.ne_of_gt ((Nat.two_pow_pos i).trans_le pw)
    have bound := (Nat.le_log2 nz).mpr pw
    have aux : p ∈ ((List.range ((H/w).log2)).map (fun j => 2^(j+1)*w-1)) := by
      apply List.mem_map.mpr
      refine ⟨i-1, List.mem_range.mpr (by omega), ?_⟩
      rw [show i-1+1=i by omega, ←eq]
      omega
    apply List.mem_map.mpr
    refine ⟨p, List.mem_filter.mpr ⟨aux, ?_⟩, rfl⟩
    simp [lo,hi,nf,prime_accept wit hp]

  let dynamicCollect (wit : ℕ → ℕ) (L H : ℕ) (O : List ℕ) : Option (List Entry) :=
    gather (fun w kept => some (dynamicEntries wit w L H kept)) H O 1 []

  have dynamicCollect_agree {wit : ℕ → ℕ} {L H : ℕ} {O : List ℕ} {xs : List Entry}
      (yes : dynamicCollect wit L H O = some xs) : ∀ e ∈ xs, e.2.2.2 = jump e.1 := by
    apply gather_agree H _ O 1 [] xs yes
    intro w kept ys out
    cases out
    intro e he
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
    rfl

  have dynamicCollect_complete {wit : ℕ → ℕ} {O F : List ℕ} {L H p i w : ℕ} {xs : List Entry}
      (pos : ∀ c ∈ O, 0<c) (sp : (w,F) ∈ splits O) (ip : 1 ≤ i) (eq : p+1=2^i*w)
      (hp : p.Prime) (lo : L ≤ p) (hi : p < H) (nf : p ∉ fixed)
      (yes : dynamicCollect wit L H O = some xs) : (⟨p,w,F.reverse,jump p⟩ : Entry) ∈ xs := by
    have b := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<2) ip)
    simp only [pow_one] at b
    have le : 2*(1*w) ≤ H := by simp only [one_mul]; omega
    obtain ⟨ys,ey,sub⟩ := gather_sound pos sp le yes
    simp only [one_mul,List.append_nil,Option.some.injEq] at ey
    rw [←ey] at sub
    exact sub _ (dynamicEntries_complete wit _ ip eq hp lo hi nf)

  let dynamicOrdered (pool : ℕ → ℕ) (cut : ℕ → ℕ → List ℕ → Bool) (fuel : ℕ) : ℕ → ℕ → List ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → Bool) (fun _ _ _ => false)
      (fun _ recur N t O =>
        if cut N t O then true else
          let A := 3*O.prod
          let B := 2^t
          let U := cutoff A B O.length
          let L := max N (B/(A-B)+1)
          let H := 8*U
          let X := 2^256*A*(H-1)^O.length*(H-3)
          let Y := (2^256+1)*B*(H+1)^(O.length+1)
          decide (B*(2^256+1) < A*2^256) && (decide (U ≤ L) ||
            match dynamicCollect pool L H O with
            | none => false
            | some cs => sweep (fun e => recur (e.1+1) (t+((e.1+1)/e.2.1).log2) (e.1::e.2.2.1))
              U (cs.insertionSort descending) X Y)) fuel

  have dynamicOrdered_zero (pool : ℕ → ℕ) (cut : ℕ → ℕ → List ℕ → Bool) (N t : ℕ) (O : List ℕ) :
      dynamicOrdered pool cut 0 N t O = false := rfl

  have dynamicOrdered_step (pool : ℕ → ℕ) (cut : ℕ → ℕ → List ℕ → Bool) (k N t : ℕ) (O : List ℕ) :
      dynamicOrdered pool cut (k+1) N t O =
      if cut N t O then true else
        let A := 3*O.prod
        let B := 2^t
        let U := cutoff A B O.length
        let L := max N (B/(A-B)+1)
        let H := 8*U
        let X := 2^256*A*(H-1)^O.length*(H-3)
        let Y := (2^256+1)*B*(H+1)^(O.length+1)
        decide (B*(2^256+1) < A*2^256) && (decide (U ≤ L) ||
          match dynamicCollect pool L H O with
          | none => false
          | some cs => sweep (fun e => dynamicOrdered pool cut k (e.1+1) (t+((e.1+1)/e.2.1).log2) (e.1::e.2.2.1))
            U (cs.insertionSort descending) X Y) := rfl

  have dynamicOrdered_sound (pool : ℕ → ℕ)
      (cut : ℕ → ℕ → List ℕ → Bool) (closed : ∀ N t O, cut N t O = true → Dead N t O) :
      ∀ k N t O, dynamicOrdered pool cut k N t O = true → Dead N t O := by
    let rec recurse_dynamicOrdered_sound (pool : ℕ → ℕ)
        (cut : ℕ → ℕ → List ℕ → Bool) (closed : ∀ N t O, cut N t O = true → Dead N t O) :
        ∀ k N t O, dynamicOrdered pool cut k N t O = true → Dead N t O
      | 0,_,_,_,h => by simp [dynamicOrdered_zero] at h
      | k+1,N,t,O,h => by
        intro R s
        by_cases done : cut N t O = true
        · exact closed N t O done R s
        let A := 3*O.prod
        let B := 2^t
        let U := cutoff A B O.length
        let L := max N (B/(A-B)+1)
        let H := 8*U
        simp only [dynamicOrdered_step,if_neg done,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
        obtain ⟨margin,run⟩ := h
        obtain ⟨z,hz,hzU⟩ := ratio_bound s (cutoff_valid A B O.length margin)
        let p := R.min' ⟨z,hz⟩
        have hp : p ∈ R := R.min'_mem _
        have least : ∀ q ∈ R, p ≤ q := fun q hq => R.min'_le q hq
        have hi : p < U := (least z hz).trans_lt hzU
        have lb : ∀ q ∈ R, L ≤ q := fun q hq => max_le (s.2.2.2.2.2.1 q hq) (within s hq)
        have hU : 4 ≤ U := Nat.le_add_right 4 _
        have high : 5 ≤ H := by dsimp only [H]; omega
        have uH : U ≤ H := by dsimp only [H]; omega
        have pass := run.resolve_left (not_le_of_gt ((lb p hp).trans_lt hi))
        change (match dynamicCollect pool L H O with
          | none => false
          | some cs => sweep (fun e => dynamicOrdered pool cut k (e.1+1) (t+((e.1+1)/e.2.1).log2) (e.1::e.2.2.1))
              U (cs.insertionSort descending) (2^256*A*(H-1)^O.length*(H-3)) ((2^256+1)*B*(H+1)^(O.length+1))) = true at pass
        cases ec : dynamicCollect pool L H O with
        | none => simp [ec] at pass
        | some cs =>
          rw [ec] at pass
          have pos : ∀ c ∈ O, 0<c := fun c h => (s.2.1 c h).pos
          have free : ∀ q ∈ R, q ∉ fixed := fun q h hq => s.2.2.2.2.1 q hq h
          have cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → p ≤ q ∧ ∃ z ∈ cs, z.1=q := by
            intro q hq hh hn
            obtain ⟨i,w,F,ip,sp,eq⟩ := shape_no_internal s hq hn
            have he := dynamicCollect_complete pos sp ip eq (s.1 q hq).1 (lb q hq) hh (free q hq) ec
            exact ⟨least q hq,_,he,rfl⟩
          obtain ⟨i,w,F,ip,sp,eq⟩ := least_shape s hp least
          have he := dynamicCollect_complete pos sp ip eq (s.1 p hp).1 (lb p hp) (hi.trans_le uH) (free p hp) ec
          let e : Entry := ⟨p,w,F.reverse,jump p⟩
          have reach := sorted_reach s high e (s.1 p hp).1.two_le cs (dynamicCollect_agree ec) cover
          have recur := sweep_find (e:=e) hi ((List.perm_insertionSort descending cs).mem_iff.mpr he) reach pass
          exact recurse_dynamicOrdered_sound pool cut closed k _ _ _ recur _ (next_dyadic s hp least sp eq)
    exact @recurse_dynamicOrdered_sound pool cut closed

  let witness (_ : ℕ) : ℕ := 1

  have given103 : Dead 104 31 [103, 3, 19, 43, 47, 61] := by
    intro R s
    apply hyp1 R
    · intro r hr
      exact ⟨(s.1 r hr).1, s.2.2.2.2.2.1 r hr, fun h => s.2.2.2.2.1 r h hr⟩
    · exact s.2.2.2.2.2.2.1
    · exact s.2.2.2.2.2.2.2.1
    · exact s.2.2.2.2.2.2.2.2

  have given127 : Dead 128 35 [127, 3, 13, 19, 43, 47, 61] := by
    intro R s
    apply hyp2 R
    · intro r hr
      exact ⟨(s.1 r hr).1, s.2.2.2.2.2.1 r hr, fun h => s.2.2.2.2.1 r h hr⟩
    · exact s.2.2.2.2.2.2.1
    · exact s.2.2.2.2.2.2.2.1
    · exact s.2.2.2.2.2.2.2.2

  let marked (xs : List (ℕ × ℕ × List ℕ)) (N t : ℕ) (O : List ℕ) : Bool :=
    xs.any (fun x => x.1 == N && x.2.1 == t && x.2.2 == O)

  have marked_sound (xs : List (ℕ × ℕ × List ℕ))
      (hs : ∀ x ∈ xs, Dead x.1 x.2.1 x.2.2) (N t : ℕ) (O : List ℕ) :
      marked xs N t O = true → Dead N t O := by
    intro yes
    obtain ⟨x,hx,eq⟩ := List.any_eq_true.mp yes
    simp only [Bool.and_eq_true,beq_iff_eq] at eq
    rcases eq with ⟨⟨hn,ht⟩,ho⟩
    simpa only [←hn,←ht,←ho] using hs x hx


  have advance (s : ℕ × ℕ × List ℕ) (xs : List (ℕ × ℕ × List ℕ))
      (closed : ∀ r ∈ xs, Dead r.1 r.2.1 r.2.2) (fuel : ℕ) :
      dynamicOrdered witness (marked xs) fuel s.1 s.2.1 s.2.2 = true → Dead s.1 s.2.1 s.2.2 :=
    dynamicOrdered_sound witness (marked xs) (marked_sound xs closed) fuel s.1 s.2.1 s.2.2

  have fromFour
      (dead47 : Dead 48 27 [3, 13, 19, 31, 43, 47])
      (dead71 : Dead 72 26 [13, 19, 31, 43, 71])
      (dead113 : Dead 114 24 [3, 13, 31, 43, 113])
      (dead191 : Dead 192 29 [3, 13, 19, 31, 43, 191])
      : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H4_R1.H1 := by
    intro p T hp prime ledger below close
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · apply dead47 T
      have lo := fun r (hr : r ∈ T) => (prime r hr).2.1
      refine ⟨fun r hr => ⟨(prime r hr).1, by have := lo r hr; omega⟩,
        by decide, by decide, ?_, fun r h hr => (prime r hr).2.2 h,
        fun r hr => lo r hr, ?_, ?_, ?_⟩
      · intro r h hr
        have bound : r ≤ 47 := (show ∀ q ∈ ([3, 13, 19, 31, 43, 47] : List ℕ), q ≤ 47 by decide) r h
        exact (Nat.not_lt_of_ge bound) (lo r hr)
      · obtain ⟨a,ha⟩ := ledger
        exact ⟨a, ha⟩
      · change 134217728 * (∏ r ∈ T, (r+1)) < 139273173 * (∏ r ∈ T, r)
        change 402653184 * (∏ r ∈ T, (r+1)) < 417819519 * (∏ r ∈ T, r) at below
        omega
      · change 16126731676380176540928810072895397493456529190045105431284954923696118673314234236928 * (∏ r ∈ T, r) ≤ 15541351137805832567355695254588151253139254712417116170014499277911234281641802203136 * (∏ r ∈ T, (r+1))
        change 48380195029140529622786430218686192480369587570135316293854864771088356019942702710784 * (∏ r ∈ T, r) ≤ 46624053413417497702067085763764453759417764137251348510043497833733702844925406609408 * (∏ r ∈ T, (r+1)) at close
        omega
    · apply dead71 T
      have lo := fun r (hr : r ∈ T) => (prime r hr).2.1
      refine ⟨fun r hr => ⟨(prime r hr).1, by have := lo r hr; omega⟩,
        by decide, by decide, ?_, fun r h hr => (prime r hr).2.2 h,
        fun r hr => lo r hr, ?_, ?_, ?_⟩
      · intro r h hr
        have bound : r ≤ 71 := (show ∀ q ∈ ([13, 19, 31, 43, 71] : List ℕ), q ≤ 71 by decide) r h
        exact (Nat.not_lt_of_ge bound) (lo r hr)
      · obtain ⟨a,ha⟩ := ledger
        exact ⟨a, ha⟩
      · change 67108864 * (∏ r ∈ T, (r+1)) < 70130463 * (∏ r ∈ T, r)
        change 603979776 * (∏ r ∈ T, (r+1)) < 631174167 * (∏ r ∈ T, r) at below
        omega
      · change 8120552829950301662453514292025342000251160088604272947668310635336343445427734970368 * (∏ r ∈ T, r) ≤ 7770675568902916283677847627294075626569627356208558085007249638955617140820901101568 * (∏ r ∈ T, (r+1))
        change 73084975469552714962081628628228078002260440797438456529014795718027091008849614733312 * (∏ r ∈ T, r) ≤ 69936080120126246553100628645646680639126646205877022765065246750600554267388109914112 * (∏ r ∈ T, (r+1)) at close
        omega
    · apply dead113 T
      have lo := fun r (hr : r ∈ T) => (prime r hr).2.1
      refine ⟨fun r hr => ⟨(prime r hr).1, by have := lo r hr; omega⟩,
        by decide, by decide, ?_, fun r h hr => (prime r hr).2.2 h,
        fun r hr => lo r hr, ?_, ?_, ?_⟩
      · intro r h hr
        have bound : r ≤ 113 := (show ∀ q ∈ ([3, 13, 31, 43, 113] : List ℕ), q ≤ 113 by decide) r h
        exact (Nat.not_lt_of_ge bound) (lo r hr)
      · obtain ⟨a,ha⟩ := ledger
        exact ⟨a, ha⟩
      · change 16777216 * (∏ r ∈ T, (r+1)) < 17623593 * (∏ r ∈ T, r)
        change 956301312 * (∏ r ∈ T, (r+1)) < 1004544801 * (∏ r ∈ T, r) at below
        omega
      · change 2040672653338141040453477646402217152027533928863490384921836401318769776130468610048 * (∏ r ∈ T, r) ≤ 1942668892225729070919461906823518906642406839052139521251812409738904285205225275392 * (∏ r ∈ T, (r+1))
        change 116318341240274039305848225844926377665569433945218951940544674875169877239436710772736 * (∏ r ∈ T, r) ≤ 110732126856866557042409328688940577678617189825971952711353307355117544256697840697344 * (∏ r ∈ T, (r+1)) at close
        omega
    · apply dead191 T
      have lo := fun r (hr : r ∈ T) => (prime r hr).2.1
      refine ⟨fun r hr => ⟨(prime r hr).1, by have := lo r hr; omega⟩,
        by decide, by decide, ?_, fun r h hr => (prime r hr).2.2 h,
        fun r hr => lo r hr, ?_, ?_, ?_⟩
      · intro r h hr
        have bound : r ≤ 191 := (show ∀ q ∈ ([3, 13, 19, 31, 43, 191] : List ℕ), q ≤ 191 by decide) r h
        exact (Nat.not_lt_of_ge bound) (lo r hr)
      · obtain ⟨a,ha⟩ := ledger
        exact ⟨a, ha⟩
      · change 536870912 * (∏ r ∈ T, (r+1)) < 565982469 * (∏ r ∈ T, r)
        change 1610612736 * (∏ r ∈ T, (r+1)) < 1697947407 * (∏ r ∈ T, r) at below
        omega
      · change 65536292557204547219519206891979168537238235644651385901604816817573588651128058281984 * (∏ r ∈ T, r) ≤ 62165404551223330269422781018352605012557018849668464680057997111644937126567208812544 * (∏ r ∈ T, (r+1))
        change 196608877671613641658557620675937505611714706933954157704814450452720765953384174845952 * (∏ r ∈ T, r) ≤ 186496213653669990808268343055057815037671056549005394040173991334934811379701626437632 * (∏ r ∈ T, (r+1)) at close
        omega

  obtain ⟨d47,d71,d113,d191⟩ := supplies (fun s => Dead s.1 s.2.1 s.2.2) advance given103 given127
  exact fromFour d47 d71 d113 d191

theorem noMarkedStates {P : (ℕ × ℕ × List ℕ) → Prop} : ∀ x ∈ ([] : List (ℕ × ℕ × List ℕ)), P x := by simp

theorem consMarkedStates {P : (ℕ × ℕ × List ℕ) → Prop} {s : ℕ × ℕ × List ℕ} {xs : List (ℕ × ℕ × List ℕ)}
    (hs : P s) (hr : ∀ r ∈ xs, P r) : ∀ r ∈ s::xs, P r := by
  intro r h
  rcases List.mem_cons.mp h with rfl | h
  · exact hs
  · exact hr r h

section Certificates
variable {P : (ℕ × ℕ × List ℕ) → Prop}
variable (advance :
  let fixed : Finset ℕ := {5,7,11,13,17,19,23,31,37,43,137,547}
  let cutoff (A B e : ℕ) := 4 + (2*e+4)*2^256*A / (A*2^256-B*(2^256+1))
  let properFactor (p f : ℕ) : Bool := decide (1 < f ∧ f < p) && (p%f == 0)
  let divisor (p : ℕ) : ℕ :=
    if p%3 = 0 then 3 else
    if p%5 = 0 then 5 else
    if p%7 = 0 then 7 else
    if p%11 = 0 then 11 else
    if p%13 = 0 then 13 else
    if p%17 = 0 then 17 else
    if p%19 = 0 then 19 else
    if p%23 = 0 then 23 else
    if p%29 = 0 then 29 else
    if p%31 = 0 then 31 else
    let h := p%127
    (if h < 63 then (if h < 31 then (if h < 15 then (if h < 7 then (if h < 3 then (if h < 1 then (127) else (if h < 2 then (if p%43 = 0 then 43 else if p%233 = 0 then 233 else if p%431 = 0 then 431 else 2017) else (if p%37 = 0 then 37 else if p%107 = 0 then 107 else 263))) else (if h < 5 then (if h < 4 then (if p%47 = 0 then 47 else if p%223 = 0 then 223 else 373) else (71)) else (if h < 6 then (1571) else (if p%71 = 0 then 71 else if p%167 = 0 then 167 else 379)))) else (if h < 11 then (if h < 9 then (if h < 8 then (if p%43 = 0 then 43 else if p%101 = 0 then 101 else if p%277 = 0 then 277 else 349) else (if p%43 = 0 then 43 else 1171)) else (if h < 10 then (37) else (if p%397 = 0 then 397 else if p%521 = 0 then 521 else if p%541 = 0 then 541 else 839))) else (if h < 13 then (if h < 12 then (43) else (if p%61 = 0 then 61 else 79)) else (if h < 14 then (if p%43 = 0 then 43 else if p%47 = 0 then 47 else if p%6343 = 0 then 6343 else if p%9241 = 0 then 9241 else 291869) else (if p%53 = 0 then 53 else if p%233 = 0 then 233 else if p%251 = 0 then 251 else 130969))))) else (if h < 23 then (if h < 19 then (if h < 17 then (if h < 16 then (499507) else (1)) else (if h < 18 then (if p%97 = 0 then 97 else 607) else (37))) else (if h < 21 then (if h < 20 then (if p%59 = 0 then 59 else if p%281 = 0 then 281 else if p%401 = 0 then 401 else if p%3499 = 0 then 3499 else 8287) else (1)) else (if h < 22 then (if p%47 = 0 then 47 else if p%59 = 0 then 59 else if p%113 = 0 then 113 else 239) else (if p%53 = 0 then 53 else if p%103 = 0 then 103 else if p%487 = 0 then 487 else 1447)))) else (if h < 27 then (if h < 25 then (if h < 24 then (if p%37 = 0 then 37 else if p%73 = 0 then 73 else if p%229 = 0 then 229 else 383) else (if p%53 = 0 then 53 else if p%3371 = 0 then 3371 else 8747)) else (if h < 26 then (if p%647 = 0 then 647 else 14821) else (if p%139 = 0 then 139 else 761))) else (if h < 29 then (if h < 28 then (if p%37 = 0 then 37 else if p%163 = 0 then 163 else if p%673 = 0 then 673 else 5167) else (47)) else (if h < 30 then (if p%37 = 0 then 37 else 3083) else (if p%41 = 0 then 41 else if p%5743 = 0 then 5743 else if p%7699 = 0 then 7699 else 117251)))))) else (if h < 47 then (if h < 39 then (if h < 35 then (if h < 33 then (if h < 32 then (if p%433 = 0 then 433 else if p%677 = 0 then 677 else 743) else (if p%103 = 0 then 103 else if p%641 = 0 then 641 else 12437)) else (if h < 34 then (if p%59 = 0 then 59 else if p%137 = 0 then 137 else if p%349 = 0 then 349 else 571) else (if p%53 = 0 then 53 else 51137))) else (if h < 37 then (if h < 36 then (if p%131 = 0 then 131 else if p%149 = 0 then 149 else if p%223 = 0 then 223 else 911) else (if p%101 = 0 then 101 else 60089)) else (if h < 38 then (if p%103 = 0 then 103 else 199) else (if p%59 = 0 then 59 else 113)))) else (if h < 43 then (if h < 41 then (if h < 40 then (1) else (if p%61 = 0 then 61 else if p%79 = 0 then 79 else 857)) else (if h < 42 then (if p%43 = 0 then 43 else if p%79 = 0 then 79 else 653) else (if p%61 = 0 then 61 else if p%89 = 0 then 89 else 66697))) else (if h < 45 then (if h < 44 then (if p%43 = 0 then 43 else if p%53 = 0 then 53 else if p%71 = 0 then 71 else if p%3299 = 0 then 3299 else 31387) else (139)) else (if h < 46 then (if p%37 = 0 then 37 else if p%509 = 0 then 509 else if p%641 = 0 then 641 else 4523) else (if p%167 = 0 then 167 else 2381))))) else (if h < 55 then (if h < 51 then (if h < 49 then (if h < 48 then (if p%1987 = 0 then 1987 else 10939) else (if p%2731 = 0 then 2731 else 2819)) else (if h < 50 then (if p%53 = 0 then 53 else 753959) else (71))) else (if h < 53 then (if h < 52 then (if p%263 = 0 then 263 else 7523) else (83)) else (if h < 54 then (if p%53 = 0 then 53 else 89) else (71)))) else (if h < 59 then (if h < 57 then (if h < 56 then (if p%37 = 0 then 37 else if p%61 = 0 then 61 else if p%293 = 0 then 293 else 2917) else (if p%47 = 0 then 47 else if p%73 = 0 then 73 else 79)) else (if h < 58 then (if p%983 = 0 then 983 else 79559) else (if p%41 = 0 then 41 else if p%67 = 0 then 67 else 99089))) else (if h < 61 then (if h < 60 then (if p%97 = 0 then 97 else if p%317 = 0 then 317 else if p%2339 = 0 then 2339 else if p%2843 = 0 then 2843 else 20693) else (if p%37 = 0 then 37 else if p%179 = 0 then 179 else if p%311 = 0 then 311 else 397)) else (if h < 62 then (if p%103 = 0 then 103 else if p%313 = 0 then 313 else 17209) else (if p%73 = 0 then 73 else if p%109 = 0 then 109 else if p%179 = 0 then 179 else if p%21407 = 0 then 21407 else 25667))))))) else (if h < 95 then (if h < 79 then (if h < 71 then (if h < 67 then (if h < 65 then (if h < 64 then (if p%13367 = 0 then 13367 else 152441) else (70439)) else (if h < 66 then (if p%37 = 0 then 37 else 77261) else (if p%47 = 0 then 47 else if p%463 = 0 then 463 else 8941))) else (if h < 69 then (if h < 68 then (701) else (if p%37 = 0 then 37 else if p%59 = 0 then 59 else 571)) else (if h < 70 then (if p%37 = 0 then 37 else 16633) else (419)))) else (if h < 75 then (if h < 73 then (if h < 72 then (if p%61 = 0 then 61 else 12697) else (881)) else (if h < 74 then (if p%43 = 0 then 43 else 769) else (if p%43 = 0 then 43 else if p%149 = 0 then 149 else if p%1609 = 0 then 1609 else if p%1867 = 0 then 1867 else 11779))) else (if h < 77 then (if h < 76 then (if p%41 = 0 then 41 else if p%71 = 0 then 71 else 881) else (if p%47 = 0 then 47 else 503)) else (if h < 78 then (if p%59 = 0 then 59 else if p%67 = 0 then 67 else 46219) else (59))))) else (if h < 87 then (if h < 83 then (if h < 81 then (if h < 80 then (1) else (if p%43 = 0 then 43 else 79)) else (if h < 82 then (1) else (if p%37 = 0 then 37 else if p%41 = 0 then 41 else if p%59 = 0 then 59 else if p%677 = 0 then 677 else 6091))) else (if h < 85 then (if h < 84 then (if p%43 = 0 then 43 else if p%109 = 0 then 109 else if p%167 = 0 then 167 else if p%1637 = 0 then 1637 else 91921) else (if p%43 = 0 then 43 else if p%283 = 0 then 283 else 15241)) else (if h < 86 then (if p%47 = 0 then 47 else if p%73 = 0 then 73 else 1511) else (if p%41 = 0 then 41 else if p%349 = 0 then 349 else if p%631 = 0 then 631 else 1483)))) else (if h < 91 then (if h < 89 then (if h < 88 then (394039) else (if p%53 = 0 then 53 else 505501)) else (if h < 90 then (if p%53 = 0 then 53 else if p%73 = 0 then 73 else if p%347 = 0 then 347 else 4073) else (if p%137 = 0 then 137 else if p%1607 = 0 then 1607 else 28627))) else (if h < 93 then (if h < 92 then (if p%47 = 0 then 47 else if p%73 = 0 then 73 else if p%179 = 0 then 179 else 337) else (if p%83 = 0 then 83 else 359)) else (if h < 94 then (if p%47 = 0 then 47 else 53) else (if p%47 = 0 then 47 else if p%59 = 0 then 59 else if p%61 = 0 then 61 else 73)))))) else (if h < 111 then (if h < 103 then (if h < 99 then (if h < 97 then (if h < 96 then (if p%53 = 0 then 53 else if p%67 = 0 then 67 else if p%823 = 0 then 823 else 20333) else (if p%59 = 0 then 59 else if p%37 = 0 then 37 else if p%43 = 0 then 43 else if p%53 = 0 then 53 else if p%457 = 0 then 457 else 491)) else (if h < 98 then (if p%37 = 0 then 37 else if p%89 = 0 then 89 else if p%1013 = 0 then 1013 else 8293) else (if p%41 = 0 then 41 else if p%47 = 0 then 47 else if p%409 = 0 then 409 else 7127))) else (if h < 101 then (if h < 100 then (if p%37 = 0 then 37 else if p%43 = 0 then 43 else if p%557 = 0 then 557 else if p%5351 = 0 then 5351 else 38287) else (if p%41 = 0 then 41 else if p%113 = 0 then 113 else if p%1123 = 0 then 1123 else 10639)) else (if h < 102 then (1) else (if p%37 = 0 then 37 else 43)))) else (if h < 107 then (if h < 105 then (if h < 104 then (1) else (89)) else (if h < 106 then (if p%41 = 0 then 41 else if p%61 = 0 then 61 else if p%83 = 0 then 83 else 7607) else (if p%41 = 0 then 41 else 2111))) else (if h < 109 then (if h < 108 then (if p%43 = 0 then 43 else if p%53 = 0 then 53 else if p%191 = 0 then 191 else 33773) else (if p%421 = 0 then 421 else 5197)) else (if h < 110 then (if p%211 = 0 then 211 else if p%761 = 0 then 761 else if p%1013 = 0 then 1013 else 193841) else (if p%59 = 0 then 59 else if p%487 = 0 then 487 else 7247))))) else (if h < 119 then (if h < 115 then (if h < 113 then (if h < 112 then (1) else (1)) else (if h < 114 then (if p%43 = 0 then 43 else if p%47 = 0 then 47 else if p%179 = 0 then 179 else if p%499 = 0 then 499 else if p%877 = 0 then 877 else 2447) else (1))) else (if h < 117 then (if h < 116 then (if p%37 = 0 then 37 else if p%97 = 0 then 97 else 199) else (113)) else (if h < 118 then (if p%131 = 0 then 131 else if p%173 = 0 then 173 else 11439557) else (if p%43 = 0 then 43 else if p%59 = 0 then 59 else if p%109 = 0 then 109 else if p%191 = 0 then 191 else if p%1531 = 0 then 1531 else 203971)))) else (if h < 123 then (if h < 121 then (if h < 120 then (if p%409 = 0 then 409 else if p%1543 = 0 then 1543 else 5147) else (if p%97 = 0 then 97 else if p%227 = 0 then 227 else if p%3433 = 0 then 3433 else if p%20897 = 0 then 20897 else 23789)) else (if h < 122 then (if p%73 = 0 then 73 else if p%1213 = 0 then 1213 else 768983) else (if p%53 = 0 then 53 else if p%181 = 0 then 181 else if p%701 = 0 then 701 else 11351))) else (if h < 125 then (if h < 124 then (if p%37 = 0 then 37 else if p%59 = 0 then 59 else 743) else (if p%89 = 0 then 89 else if p%157 = 0 then 157 else if p%173 = 0 then 173 else if p%233 = 0 then 233 else if p%251 = 0 then 251 else if p%709 = 0 then 709 else if p%2113 = 0 then 2113 else 2137)) else (if h < 126 then (if p%41 = 0 then 41 else if p%47 = 0 then 47 else if p%59 = 0 then 59 else if p%83 = 0 then 83 else 1381) else (if p%37 = 0 then 37 else if p%113 = 0 then 113 else if p%41 = 0 then 41 else if p%43 = 0 then 43 else if p%47 = 0 then 47 else if p%67 = 0 then 67 else if p%73 = 0 then 73 else if p%83 = 0 then 83 else if p%89 = 0 then 89 else if p%131 = 0 then 131 else if p%137 = 0 then 137 else if p%149 = 0 then 149 else if p%281 = 0 then 281 else if p%487 = 0 then 487 else if p%887 = 0 then 887 else if p%1069 = 0 then 1069 else if p%1249 = 0 then 1249 else if p%4993 = 0 then 4993 else 16381))))))))
  let knownComposite (n : ℕ) : Bool := properFactor n (divisor n)
  let jump (p : ℕ) : ℕ :=
    if knownComposite (2*p-1) then
      if knownComposite (4*p-1) then
        if knownComposite (6*p-1) then 4 else 3
      else 2
    else 1
  let Entry := ℕ × ℕ × List ℕ × ℕ
  let gather (f : ℕ → List ℕ → Option (List Entry)) (H : ℕ) (O : List ℕ) : ℕ → List ℕ → Option (List Entry) :=
    List.rec (motive := fun _ : List ℕ => ℕ → List ℕ → Option (List Entry)) f
      (fun c _ recur d kept => do
        let left ← recur d (c::kept)
        if H < 2*(c*d) then return left
        let right ← recur (c*d) kept
        return left ++ right) O
  let descending (a b : Entry) : Prop := b.1 ≤ a.1
  letI : DecidableRel descending := fun a b => Nat.decLe b.1 a.1
  let sweep (test : Entry → Bool) (U : ℕ) (xs : List Entry) : ℕ → ℕ → Bool :=
    List.rec (motive := fun _ : List Entry => ℕ → ℕ → Bool) (fun _ _ => true)
      (fun e _ recur X Y =>
        let X' := X*(e.2.2.2*e.1-1)
        let Y' := Y*(e.2.2.2*(e.1+1))
        (decide (U ≤ e.1) || decide (Y' < X') || test e) && recur X' Y') xs
  let dynamicAccept (witness : ℕ → ℕ) (p : ℕ) : Bool :=
    !(knownComposite p || properFactor p (witness p))
  let dynamicEntries (wit : ℕ → ℕ) (w L H : ℕ) (kept : List ℕ) : List Entry :=
    let ps := (List.range ((H / w).log2)).map (fun j => 2^(j+1)*w-1)
    (ps.filter (fun p => decide (L ≤ p ∧ p < H) && (decide (547 < p) || decide (p ∉ fixed)) && dynamicAccept wit p)).map
      (fun p => ⟨p,w,kept,jump p⟩)
  let dynamicCollect (wit : ℕ → ℕ) (L H : ℕ) (O : List ℕ) : Option (List Entry) :=
    gather (fun w kept => some (dynamicEntries wit w L H kept)) H O 1 []
  let dynamicOrdered (pool : ℕ → ℕ) (cut : ℕ → ℕ → List ℕ → Bool) (fuel : ℕ) : ℕ → ℕ → List ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → Bool) (fun _ _ _ => false)
      (fun _ recur N t O =>
        if cut N t O then true else
          let A := 3*O.prod
          let B := 2^t
          let U := cutoff A B O.length
          let L := max N (B/(A-B)+1)
          let H := 8*U
          let X := 2^256*A*(H-1)^O.length*(H-3)
          let Y := (2^256+1)*B*(H+1)^(O.length+1)
          decide (B*(2^256+1) < A*2^256) && (decide (U ≤ L) ||
            match dynamicCollect pool L H O with
            | none => false
            | some cs => sweep (fun e => recur (e.1+1) (t+((e.1+1)/e.2.1).log2) (e.1::e.2.2.1))
              U (cs.insertionSort descending) X Y)) fuel
  let witness (_ : ℕ) : ℕ := 1
  let marked (xs : List (ℕ × ℕ × List ℕ)) (N t : ℕ) (O : List ℕ) : Bool :=
    xs.any (fun x => x.1 == N && x.2.1 == t && x.2.2 == O)
  ∀ (s : ℕ × ℕ × List ℕ) (xs : List (ℕ × ℕ × List ℕ)), (∀ r ∈ xs, P r) →
    ∀ fuel : ℕ, dynamicOrdered witness (marked xs) fuel s.1 s.2.1 s.2.2 = true → P s)
variable (start103 : P (104,31,[103,3,19,43,47,61]))
variable (start127 : P (128,35,[127,3,13,19,43,47,61]))
include advance start103 start127

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem block0 : P (128,37,[127,3,19,31,43,47,103]) :=
  advance (128,37,[127,3,19,31,43,47,103]) [] noMarkedStates 6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem block1 : P (4194272,117,[4194271,262111,28927,487,43,6007,26407,524287]) :=
  advance (4194272,117,[4194271,262111,28927,487,43,6007,26407,524287]) [] noMarkedStates 9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem block2 : P (262112,93,[262111,28927,487,43,6007,26407,131071]) :=
  advance (262112,93,[262111,28927,487,43,6007,26407,131071]) [(4194272,117,[4194271,262111,28927,487,43,6007,26407,524287])] (consMarkedStates (block1 advance start103 start127) noMarkedStates) 9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem block3 : P (28928,71,[28927,8191,487,43,6007,26407]) :=
  advance (28928,71,[28927,8191,487,43,6007,26407]) [(262112,93,[262111,28927,487,43,6007,26407,131071])] (consMarkedStates (block2 advance start103 start127) noMarkedStates) 11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem block4 : P (8192,60,[8191,3301,487,113,43,6007]) :=
  advance (8192,60,[8191,3301,487,113,43,6007]) [(28928,71,[28927,8191,487,43,6007,26407])] (consMarkedStates (block3 advance start103 start127) noMarkedStates) 11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem block5 : P (262112,90,[262111,52813,487,113,751,5503,131071]) :=
  advance (262112,90,[262111,52813,487,113,751,5503,131071]) [] noMarkedStates 12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem block6 : P (524288,101,[524287,16381,5503,751,113,487,3301,131071]) :=
  advance (524288,101,[524287,16381,5503,751,113,487,3301,131071]) [] noMarkedStates 10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem block7 : P (8192,64,[8191,3301,487,113,751,5503]) :=
  advance (8192,64,[8191,3301,487,113,751,5503]) [(262112,90,[262111,52813,487,113,751,5503,131071]),(524288,101,[524287,16381,5503,751,113,487,3301,131071])] (consMarkedStates (block5 advance start103 start127) (consMarkedStates (block6 advance start103 start127) noMarkedStates)) 11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem block8 : P (1994624,113,[1994623,1048573,131071,1663,43,127,751,1851391]) :=
  advance (1994624,113,[1994623,1048573,131071,1663,43,127,751,1851391]) [] noMarkedStates 11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem block9 : P (4194272,121,[4194271,1851391,1048573,43,751,1689607,1994623]) :=
  advance (4194272,121,[4194271,1851391,1048573,43,751,1689607,1994623]) [] noMarkedStates 8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem block10 : P (1994624,119,[1994623,699007,131071,1663,751,524287,1851391]) :=
  advance (1994624,119,[1994623,699007,131071,1663,751,524287,1851391]) [] noMarkedStates 10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem block11 : P (699008,98,[699007,131071,1663,113,751,15583,524287]) :=
  advance (699008,98,[699007,131071,1663,113,751,15583,524287]) [(1994624,119,[1994623,699007,131071,1663,751,524287,1851391])] (consMarkedStates (block10 advance start103 start127) noMarkedStates) 11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem block12 : P (524288,91,[524287,15583,751,127,43,113,1663,131071]) :=
  advance (524288,91,[524287,15583,751,127,43,113,1663,131071]) [(1994624,113,[1994623,1048573,131071,1663,43,127,751,1851391]),(4194272,121,[4194271,1851391,1048573,43,751,1689607,1994623]),(699008,98,[699007,131071,1663,113,751,15583,524287])] (consMarkedStates (block8 advance start103 start127) (consMarkedStates (block9 advance start103 start127) (consMarkedStates (block11 advance start103 start127) noMarkedStates))) 8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem block13 : P (752,43,[751,127,43,13,113,487]) :=
  advance (752,43,[751,127,43,13,113,487]) [(8192,60,[8191,3301,487,113,43,6007]),(8192,64,[8191,3301,487,113,751,5503]),(524288,91,[524287,15583,751,127,43,113,1663,131071])] (consMarkedStates (block4 advance start103 start127) (consMarkedStates (block7 advance start103 start127) (consMarkedStates (block12 advance start103 start127) noMarkedStates))) 10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem block14 : P (62,28,[61,47,43,19,13,3]) :=
  advance (62,28,[61,47,43,19,13,3]) [(128,35,[127,3,13,19,43,47,61]),(752,43,[751,127,43,13,113,487]),(104,31,[103,3,19,43,47,61])] (consMarkedStates start127 (consMarkedStates (block13 advance start103 start127) (consMarkedStates start103 noMarkedStates))) 7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem block15 : P (48,27,[3,13,19,31,43,47]) :=
  advance (48,27,[3,13,19,31,43,47]) [(128,37,[127,3,19,31,43,47,103]),(62,28,[61,47,43,19,13,3])] (consMarkedStates (block0 advance start103 start127) (consMarkedStates (block14 advance start103 start127) noMarkedStates)) 5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem small71 : P (72,26,[13,19,31,43,71]) :=
  advance (72,26,[13,19,31,43,71]) [] noMarkedStates 48 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem small113 : P (114,24,[3,13,31,43,113]) :=
  advance (114,24,[3,13,31,43,113]) [] noMarkedStates 48 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem small191 : P (192,29,[3,13,19,31,43,191]) :=
  advance (192,29,[3,13,19,31,43,191]) [] noMarkedStates 48 (by decide +kernel)

theorem certifiedRoots : P (48,27,[3,13,19,31,43,47]) ∧ P (72,26,[13,19,31,43,71]) ∧ P (114,24,[3,13,31,43,113]) ∧ P (192,29,[3,13,19,31,43,191]) :=
  ⟨block15 advance start103 start127, small71 advance start103 start127,
    small113 advance start103 start127, small191 advance start103 start127⟩

end Certificates

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H4_R1.H1 := by
  let divisor (p : ℕ) : ℕ :=
    if p%3 = 0 then 3 else
    if p%5 = 0 then 5 else
    if p%7 = 0 then 7 else
    if p%11 = 0 then 11 else
    if p%13 = 0 then 13 else
    if p%17 = 0 then 17 else
    if p%19 = 0 then 19 else
    if p%23 = 0 then 23 else
    if p%29 = 0 then 29 else
    if p%31 = 0 then 31 else
    let h := p%127
    (if h < 63 then (if h < 31 then (if h < 15 then (if h < 7 then (if h < 3 then (if h < 1 then (127) else (if h < 2 then (if p%43 = 0 then 43 else if p%233 = 0 then 233 else if p%431 = 0 then 431 else 2017) else (if p%37 = 0 then 37 else if p%107 = 0 then 107 else 263))) else (if h < 5 then (if h < 4 then (if p%47 = 0 then 47 else if p%223 = 0 then 223 else 373) else (71)) else (if h < 6 then (1571) else (if p%71 = 0 then 71 else if p%167 = 0 then 167 else 379)))) else (if h < 11 then (if h < 9 then (if h < 8 then (if p%43 = 0 then 43 else if p%101 = 0 then 101 else if p%277 = 0 then 277 else 349) else (if p%43 = 0 then 43 else 1171)) else (if h < 10 then (37) else (if p%397 = 0 then 397 else if p%521 = 0 then 521 else if p%541 = 0 then 541 else 839))) else (if h < 13 then (if h < 12 then (43) else (if p%61 = 0 then 61 else 79)) else (if h < 14 then (if p%43 = 0 then 43 else if p%47 = 0 then 47 else if p%6343 = 0 then 6343 else if p%9241 = 0 then 9241 else 291869) else (if p%53 = 0 then 53 else if p%233 = 0 then 233 else if p%251 = 0 then 251 else 130969))))) else (if h < 23 then (if h < 19 then (if h < 17 then (if h < 16 then (499507) else (1)) else (if h < 18 then (if p%97 = 0 then 97 else 607) else (37))) else (if h < 21 then (if h < 20 then (if p%59 = 0 then 59 else if p%281 = 0 then 281 else if p%401 = 0 then 401 else if p%3499 = 0 then 3499 else 8287) else (1)) else (if h < 22 then (if p%47 = 0 then 47 else if p%59 = 0 then 59 else if p%113 = 0 then 113 else 239) else (if p%53 = 0 then 53 else if p%103 = 0 then 103 else if p%487 = 0 then 487 else 1447)))) else (if h < 27 then (if h < 25 then (if h < 24 then (if p%37 = 0 then 37 else if p%73 = 0 then 73 else if p%229 = 0 then 229 else 383) else (if p%53 = 0 then 53 else if p%3371 = 0 then 3371 else 8747)) else (if h < 26 then (if p%647 = 0 then 647 else 14821) else (if p%139 = 0 then 139 else 761))) else (if h < 29 then (if h < 28 then (if p%37 = 0 then 37 else if p%163 = 0 then 163 else if p%673 = 0 then 673 else 5167) else (47)) else (if h < 30 then (if p%37 = 0 then 37 else 3083) else (if p%41 = 0 then 41 else if p%5743 = 0 then 5743 else if p%7699 = 0 then 7699 else 117251)))))) else (if h < 47 then (if h < 39 then (if h < 35 then (if h < 33 then (if h < 32 then (if p%433 = 0 then 433 else if p%677 = 0 then 677 else 743) else (if p%103 = 0 then 103 else if p%641 = 0 then 641 else 12437)) else (if h < 34 then (if p%59 = 0 then 59 else if p%137 = 0 then 137 else if p%349 = 0 then 349 else 571) else (if p%53 = 0 then 53 else 51137))) else (if h < 37 then (if h < 36 then (if p%131 = 0 then 131 else if p%149 = 0 then 149 else if p%223 = 0 then 223 else 911) else (if p%101 = 0 then 101 else 60089)) else (if h < 38 then (if p%103 = 0 then 103 else 199) else (if p%59 = 0 then 59 else 113)))) else (if h < 43 then (if h < 41 then (if h < 40 then (1) else (if p%61 = 0 then 61 else if p%79 = 0 then 79 else 857)) else (if h < 42 then (if p%43 = 0 then 43 else if p%79 = 0 then 79 else 653) else (if p%61 = 0 then 61 else if p%89 = 0 then 89 else 66697))) else (if h < 45 then (if h < 44 then (if p%43 = 0 then 43 else if p%53 = 0 then 53 else if p%71 = 0 then 71 else if p%3299 = 0 then 3299 else 31387) else (139)) else (if h < 46 then (if p%37 = 0 then 37 else if p%509 = 0 then 509 else if p%641 = 0 then 641 else 4523) else (if p%167 = 0 then 167 else 2381))))) else (if h < 55 then (if h < 51 then (if h < 49 then (if h < 48 then (if p%1987 = 0 then 1987 else 10939) else (if p%2731 = 0 then 2731 else 2819)) else (if h < 50 then (if p%53 = 0 then 53 else 753959) else (71))) else (if h < 53 then (if h < 52 then (if p%263 = 0 then 263 else 7523) else (83)) else (if h < 54 then (if p%53 = 0 then 53 else 89) else (71)))) else (if h < 59 then (if h < 57 then (if h < 56 then (if p%37 = 0 then 37 else if p%61 = 0 then 61 else if p%293 = 0 then 293 else 2917) else (if p%47 = 0 then 47 else if p%73 = 0 then 73 else 79)) else (if h < 58 then (if p%983 = 0 then 983 else 79559) else (if p%41 = 0 then 41 else if p%67 = 0 then 67 else 99089))) else (if h < 61 then (if h < 60 then (if p%97 = 0 then 97 else if p%317 = 0 then 317 else if p%2339 = 0 then 2339 else if p%2843 = 0 then 2843 else 20693) else (if p%37 = 0 then 37 else if p%179 = 0 then 179 else if p%311 = 0 then 311 else 397)) else (if h < 62 then (if p%103 = 0 then 103 else if p%313 = 0 then 313 else 17209) else (if p%73 = 0 then 73 else if p%109 = 0 then 109 else if p%179 = 0 then 179 else if p%21407 = 0 then 21407 else 25667))))))) else (if h < 95 then (if h < 79 then (if h < 71 then (if h < 67 then (if h < 65 then (if h < 64 then (if p%13367 = 0 then 13367 else 152441) else (70439)) else (if h < 66 then (if p%37 = 0 then 37 else 77261) else (if p%47 = 0 then 47 else if p%463 = 0 then 463 else 8941))) else (if h < 69 then (if h < 68 then (701) else (if p%37 = 0 then 37 else if p%59 = 0 then 59 else 571)) else (if h < 70 then (if p%37 = 0 then 37 else 16633) else (419)))) else (if h < 75 then (if h < 73 then (if h < 72 then (if p%61 = 0 then 61 else 12697) else (881)) else (if h < 74 then (if p%43 = 0 then 43 else 769) else (if p%43 = 0 then 43 else if p%149 = 0 then 149 else if p%1609 = 0 then 1609 else if p%1867 = 0 then 1867 else 11779))) else (if h < 77 then (if h < 76 then (if p%41 = 0 then 41 else if p%71 = 0 then 71 else 881) else (if p%47 = 0 then 47 else 503)) else (if h < 78 then (if p%59 = 0 then 59 else if p%67 = 0 then 67 else 46219) else (59))))) else (if h < 87 then (if h < 83 then (if h < 81 then (if h < 80 then (1) else (if p%43 = 0 then 43 else 79)) else (if h < 82 then (1) else (if p%37 = 0 then 37 else if p%41 = 0 then 41 else if p%59 = 0 then 59 else if p%677 = 0 then 677 else 6091))) else (if h < 85 then (if h < 84 then (if p%43 = 0 then 43 else if p%109 = 0 then 109 else if p%167 = 0 then 167 else if p%1637 = 0 then 1637 else 91921) else (if p%43 = 0 then 43 else if p%283 = 0 then 283 else 15241)) else (if h < 86 then (if p%47 = 0 then 47 else if p%73 = 0 then 73 else 1511) else (if p%41 = 0 then 41 else if p%349 = 0 then 349 else if p%631 = 0 then 631 else 1483)))) else (if h < 91 then (if h < 89 then (if h < 88 then (394039) else (if p%53 = 0 then 53 else 505501)) else (if h < 90 then (if p%53 = 0 then 53 else if p%73 = 0 then 73 else if p%347 = 0 then 347 else 4073) else (if p%137 = 0 then 137 else if p%1607 = 0 then 1607 else 28627))) else (if h < 93 then (if h < 92 then (if p%47 = 0 then 47 else if p%73 = 0 then 73 else if p%179 = 0 then 179 else 337) else (if p%83 = 0 then 83 else 359)) else (if h < 94 then (if p%47 = 0 then 47 else 53) else (if p%47 = 0 then 47 else if p%59 = 0 then 59 else if p%61 = 0 then 61 else 73)))))) else (if h < 111 then (if h < 103 then (if h < 99 then (if h < 97 then (if h < 96 then (if p%53 = 0 then 53 else if p%67 = 0 then 67 else if p%823 = 0 then 823 else 20333) else (if p%59 = 0 then 59 else if p%37 = 0 then 37 else if p%43 = 0 then 43 else if p%53 = 0 then 53 else if p%457 = 0 then 457 else 491)) else (if h < 98 then (if p%37 = 0 then 37 else if p%89 = 0 then 89 else if p%1013 = 0 then 1013 else 8293) else (if p%41 = 0 then 41 else if p%47 = 0 then 47 else if p%409 = 0 then 409 else 7127))) else (if h < 101 then (if h < 100 then (if p%37 = 0 then 37 else if p%43 = 0 then 43 else if p%557 = 0 then 557 else if p%5351 = 0 then 5351 else 38287) else (if p%41 = 0 then 41 else if p%113 = 0 then 113 else if p%1123 = 0 then 1123 else 10639)) else (if h < 102 then (1) else (if p%37 = 0 then 37 else 43)))) else (if h < 107 then (if h < 105 then (if h < 104 then (1) else (89)) else (if h < 106 then (if p%41 = 0 then 41 else if p%61 = 0 then 61 else if p%83 = 0 then 83 else 7607) else (if p%41 = 0 then 41 else 2111))) else (if h < 109 then (if h < 108 then (if p%43 = 0 then 43 else if p%53 = 0 then 53 else if p%191 = 0 then 191 else 33773) else (if p%421 = 0 then 421 else 5197)) else (if h < 110 then (if p%211 = 0 then 211 else if p%761 = 0 then 761 else if p%1013 = 0 then 1013 else 193841) else (if p%59 = 0 then 59 else if p%487 = 0 then 487 else 7247))))) else (if h < 119 then (if h < 115 then (if h < 113 then (if h < 112 then (1) else (1)) else (if h < 114 then (if p%43 = 0 then 43 else if p%47 = 0 then 47 else if p%179 = 0 then 179 else if p%499 = 0 then 499 else if p%877 = 0 then 877 else 2447) else (1))) else (if h < 117 then (if h < 116 then (if p%37 = 0 then 37 else if p%97 = 0 then 97 else 199) else (113)) else (if h < 118 then (if p%131 = 0 then 131 else if p%173 = 0 then 173 else 11439557) else (if p%43 = 0 then 43 else if p%59 = 0 then 59 else if p%109 = 0 then 109 else if p%191 = 0 then 191 else if p%1531 = 0 then 1531 else 203971)))) else (if h < 123 then (if h < 121 then (if h < 120 then (if p%409 = 0 then 409 else if p%1543 = 0 then 1543 else 5147) else (if p%97 = 0 then 97 else if p%227 = 0 then 227 else if p%3433 = 0 then 3433 else if p%20897 = 0 then 20897 else 23789)) else (if h < 122 then (if p%73 = 0 then 73 else if p%1213 = 0 then 1213 else 768983) else (if p%53 = 0 then 53 else if p%181 = 0 then 181 else if p%701 = 0 then 701 else 11351))) else (if h < 125 then (if h < 124 then (if p%37 = 0 then 37 else if p%59 = 0 then 59 else 743) else (if p%89 = 0 then 89 else if p%157 = 0 then 157 else if p%173 = 0 then 173 else if p%233 = 0 then 233 else if p%251 = 0 then 251 else if p%709 = 0 then 709 else if p%2113 = 0 then 2113 else 2137)) else (if h < 126 then (if p%41 = 0 then 41 else if p%47 = 0 then 47 else if p%59 = 0 then 59 else if p%83 = 0 then 83 else 1381) else (if p%37 = 0 then 37 else if p%113 = 0 then 113 else if p%41 = 0 then 41 else if p%43 = 0 then 43 else if p%47 = 0 then 47 else if p%67 = 0 then 67 else if p%73 = 0 then 73 else if p%83 = 0 then 83 else if p%89 = 0 then 89 else if p%131 = 0 then 131 else if p%137 = 0 then 137 else if p%149 = 0 then 149 else if p%281 = 0 then 281 else if p%487 = 0 then 487 else if p%887 = 0 then 887 else if p%1069 = 0 then 1069 else if p%1249 = 0 then 1249 else if p%4993 = 0 then 4993 else 16381))))))))
  apply mathematicalBridge divisor
  exact fun P advance start103 start127 => @certifiedRoots P advance start103 start127

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H4_R1_H1_R1
