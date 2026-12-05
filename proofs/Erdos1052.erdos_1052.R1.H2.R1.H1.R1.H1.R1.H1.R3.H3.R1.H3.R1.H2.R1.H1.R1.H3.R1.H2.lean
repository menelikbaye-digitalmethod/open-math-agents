import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
/- References:
hkvst et al., ordered finite search, 2026, https://github.com/lefttosolve2/open-math-agents/pull/87843
Open Math Agents contributors, mathematicalBridge, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H1.R1.H4.R1.H1.R1.lean
-/
namespace UnitaryGap43
open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound tail_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B
   two_pow_of_no_odd_prime)
private def fixed : Finset ℕ := {137,547}

private theorem factorProduct (S : Finset ℕ) (pr : ∀ x ∈ S, x.Prime) (r : ℕ) :
    (∏ x ∈ S, x).factorization r = if r ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod (fun x hx => (pr x hx).ne_zero), Finsupp.finsetSum_apply]
  have eq : ∀ x ∈ S, x.factorization r = if r = x then 1 else 0 := by
    intro x hx
    rw [(pr x hx).factorization, Finsupp.single_apply]
    simp [eq_comm]
  rw [Finset.sum_congr rfl eq]
  simp

private theorem factorBudget {R F : Finset ℕ} (prime : ∀ q ∈ R ∪ F, q.Prime)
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

private def weight (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

private theorem tailEstimate {R F : Finset ℕ} {N : ℕ} (hN : 5 ≤ N)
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

private def splits (O : List ℕ) : List (ℕ × List ℕ) :=
  List.rec (motive := fun _ : List ℕ => List (ℕ × List ℕ)) [(1,[])]
    (fun c _ rest => rest.map (fun u => (u.1, c::u.2)) ++ rest.map (fun u => (c*u.1,u.2))) O

private theorem split_of_dvd : ∀ (O : List ℕ), (∀ c ∈ O, c.Prime) →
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

private theorem split_resources : ∀ {O : List ℕ} {d : ℕ} {F : List ℕ},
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

private def Feasible (R : Finset ℕ) (O : List ℕ) (N A B : ℕ) : Prop :=
    (∀ q ∈ R, q.Prime ∧ 3 < q) ∧
    (∀ q ∈ O, q.Prime) ∧
    (O.Nodup) ∧
    (∀ q ∈ O, q ∉ R) ∧
    (∀ q ∈ fixed, q ∉ R) ∧
    (∀ q ∈ R, N ≤ q) ∧
    (∃ a : ℕ, (∏ q ∈ R, (q+1)) ∣ 2^a * O.prod * ∏ q ∈ R,q) ∧
    (B * (∏ q ∈ R,(q+1)) < A * ∏ q ∈ R,q) ∧
    (2^43 * A * (∏ q ∈ R,q) ≤ (2^43+1) * B * ∏ q ∈ R,(q+1))

private theorem least_shape {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ}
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

private theorem next_state {R : Finset ℕ} {O F : List ℕ} {N A B p i d : ℕ}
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

private def cutoff (A B e : ℕ) := 4 + (2*e+4)*2^43*A / (A*2^43-B*(2^43+1))

private def tailCheck (A B E U : ℕ) : Bool :=
  decide (5 ≤ U) && decide ((2^43+1)*B*(U+1)^(E+1) < 2^43*A*(U-1)^E*(U-3))

private theorem tail_loss (x : ℕ) : ∀ e : ℕ,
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

private theorem cutoff_valid (A B e : ℕ) (hdelta : B*(2^43+1) < A*2^43) :
    tailCheck A B e (cutoff A B e) = true := by
  let c := A*2^43
  let b := B*(2^43+1)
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
    rw [show (2*e+4)*2^43*A = (2*e+4)*(A*2^43) by ring]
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

private theorem ratio_bound {R : Finset ℕ} {O : List ℕ} {N A B U : ℕ}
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
  have near' : 2^43*(A:ℚ) ≤ (2^43+1)*(B:ℚ)*∏ q ∈ R,(1+1/(q:ℚ)) := by
    apply le_of_mul_le_mul_right _ ppos
    norm_num [mul_assoc] at near ⊢
    exact near
  have contradicts : (2^43+1)*(B:ℚ)*(weight U^O.length*(((U:ℚ)+1)/((U:ℚ)-3))) < 2^43*(A:ℚ) := by
    have hu : (5:ℚ) ≤ U := by exact_mod_cast h5
    have ht := (Nat.cast_lt (α:=ℚ)).mpr hn
    push_cast [Nat.cast_sub (by omega : 1 ≤ U), Nat.cast_sub (by omega : 3 ≤ U)] at ht
    unfold weight
    rw [div_pow]
    field_simp [show (0:ℚ) < U-1 by linarith, show (0:ℚ) < U-3 by linarith]
    rw [pow_succ] at ht
    nlinarith only [ht]
  exact (not_lt_of_ge (near'.trans (mul_le_mul_of_nonneg_left tail (by positivity)))) contradicts

private theorem within {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ} (s : Feasible R O N A B)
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

private def properFactor (p f : ℕ) : Bool := decide (1 < f ∧ f < p) && (p%f == 0)

private theorem noFactor {p : ℕ} (hp : p.Prime) (f : ℕ) : properFactor p f = false := by
  cases h : properFactor p f with
  | false => rfl
  | true =>
    simp only [properFactor,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with eq|eq <;> obtain ⟨low,high⟩ := h.1 <;> omega

private def firstDiv (p : ℕ) : List ℕ → ℕ
  | [] => 1
  | f :: fs => if p%f=0 then f else firstDiv p fs
private def bin0 (p : ℕ) : ℕ := firstDiv p [251, 149, 53, 113, 103, 79, 41, 107, 37, 137]
private def bin1 (p : ℕ) : ℕ := firstDiv p [631, 4987, 127, 59, 479, 643]
private def bin2 (p : ℕ) : ℕ := firstDiv p [47, 61, 43, 3659, 401, 149, 683, 1933, 269, 37, 62939, 823, 5953]
private def bin3 (p : ℕ) : ℕ := firstDiv p [53, 31, 101, 37, 89, 15193, 509]
private def bin4 (p : ℕ) : ℕ := firstDiv p [41, 79, 2237, 113, 853, 149, 89563, 179, 61]
private def bin5 (p : ℕ) : ℕ := firstDiv p [229, 601, 859, 71, 113, 43, 10289, 7253]
private def bin6 (p : ℕ) : ℕ := firstDiv p [271, 61, 397, 2777, 269, 331, 491, 167, 127, 311, 2381, 103, 47, 179, 27673]
private def bin7 (p : ℕ) : ℕ := firstDiv p [9007, 31, 41, 79559, 397, 37, 79, 11719]
private def bin8 (p : ℕ) : ℕ := firstDiv p [31, 53, 47, 41, 157, 461, 653, 307, 1571]
private def bin9 (p : ℕ) : ℕ := firstDiv p [199, 9049, 137, 47, 59, 43, 691, 5237]
private def bin10 (p : ℕ) : ℕ := firstDiv p [83, 139, 191, 317, 53, 179, 67, 23201, 1201, 31]
private def bin11 (p : ℕ) : ℕ := firstDiv p [47, 43, 31, 151, 81677, 73, 71, 43133]
private def bin12 (p : ℕ) : ℕ := firstDiv p [10459, 1091, 79, 421, 1249, 78797, 353, 97, 701, 1297847, 2111]
private def bin13 (p : ℕ) : ℕ := firstDiv p [61, 227, 389, 2143]
private def bin14 (p : ℕ) : ℕ := firstDiv p [2837, 241, 39671, 1913, 47, 83, 97, 709, 113, 53]
private def bin15 (p : ℕ) : ℕ := firstDiv p [37, 47, 521, 1083107, 547, 20107]
private def bin16 (p : ℕ) : ℕ := firstDiv p [709, 2297, 293507, 37, 239, 89, 2683, 71, 31]
private def bin17 (p : ℕ) : ℕ := firstDiv p [541, 1381, 821, 67, 79, 97, 3163, 3677, 119563]
private def bin18 (p : ℕ) : ℕ := firstDiv p [31, 157, 37, 67, 181, 97, 1429, 241, 3163]
private def bin19 (p : ℕ) : ℕ := firstDiv p [41, 181, 83, 59, 37, 31, 6131, 1087, 2423]
private def bin20 (p : ℕ) : ℕ := firstDiv p [31, 523, 47, 41, 163, 3121, 691]
private def bin21 (p : ℕ) : ℕ := firstDiv p [131, 163, 53, 127, 149, 1051, 113, 197, 173]
private def bin22 (p : ℕ) : ℕ := firstDiv p [22481, 1051, 167, 89, 1231, 47, 62143]
private def bin23 (p : ℕ) : ℕ := firstDiv p [41, 37, 223, 2081, 101, 673, 1979, 359, 829, 881, 10459, 54493]
private def bin24 (p : ℕ) : ℕ := firstDiv p [1471, 149, 159701, 47, 317, 3931, 5261, 59, 113]
private def bin25 (p : ℕ) : ℕ := firstDiv p [181, 8089, 67, 2027, 41, 5821, 97, 397, 1427]
private def bin26 (p : ℕ) : ℕ := firstDiv p [37, 1039, 23531, 5107, 983, 229, 21617, 1399, 101, 151, 67]
private def bin27 (p : ℕ) : ℕ := firstDiv p [41, 107, 431, 8779, 103, 317, 9721, 61, 197, 1493, 353, 37]
private def bin28 (p : ℕ) : ℕ := firstDiv p [29581, 2069, 661, 2731]
private def bin29 (p : ℕ) : ℕ := firstDiv p [379, 1447, 31, 97, 63667, 41, 2531, 61, 24337, 443, 16447]
private def bin30 (p : ℕ) : ℕ := firstDiv p [229, 233, 659, 31, 1459, 59, 79, 2579, 73, 89, 71, 97]
private def bin31 (p : ℕ) : ℕ := firstDiv p [149, 1109, 1163, 31, 4657, 359, 43, 827, 59, 811, 1699, 6607, 9857, 2963, 101]
private def bin32 (p : ℕ) : ℕ := firstDiv p [43, 37, 6269, 227, 347, 419, 53, 25307, 1367, 283]
private def bin33 (p : ℕ) : ℕ := firstDiv p [41, 47, 71, 58099, 223, 228049, 809, 1619]
private def bin34 (p : ℕ) : ℕ := firstDiv p [2053, 31, 83, 53, 101, 59, 2381, 37, 8423]
private def bin35 (p : ℕ) : ℕ := firstDiv p [769, 349, 23447, 47, 163, 241]
private def bin36 (p : ℕ) : ℕ := firstDiv p [37, 349, 6091, 7247, 311, 353, 5689, 5399, 173, 277, 19001, 67]
private def bin37 (p : ℕ) : ℕ := firstDiv p [53, 379, 3691, 95189, 311, 14437, 59, 53197, 83, 85571, 2521, 41]
private def bin38 (p : ℕ) : ℕ := firstDiv p [107, 853, 212293, 9851, 122653, 83, 31, 1213, 14051, 3109]
private def bin39 (p : ℕ) : ℕ := firstDiv p [47, 709, 617, 10333, 151]
private def bin40 (p : ℕ) : ℕ := firstDiv p [131, 1409, 83, 41, 389, 463, 367]
private def bin41 (p : ℕ) : ℕ := firstDiv p [37, 761, 2293, 863, 71]
private def bin42 (p : ℕ) : ℕ := firstDiv p [257, 1511, 20509, 109, 191, 83, 2521, 13903, 47, 559201, 1583]
private def bin43 (p : ℕ) : ℕ := firstDiv p [359, 67, 263, 113, 3109, 421, 5279, 1567, 79, 41]
private def bin44 (p : ℕ) : ℕ := firstDiv p [839, 97, 31, 331, 569, 41, 619, 59, 89]
private def bin45 (p : ℕ) : ℕ := firstDiv p [61, 41, 607, 107]
private def bin46 (p : ℕ) : ℕ := firstDiv p [59, 281, 3803, 599, 83, 36739]
private def bin47 (p : ℕ) : ℕ := firstDiv p [109, 67, 37, 8563, 457, 83, 281, 113, 43, 73523, 4327]
private def bin48 (p : ℕ) : ℕ := firstDiv p [691, 43, 101, 1231, 1027003, 157, 71, 113]
private def bin49 (p : ℕ) : ℕ := firstDiv p [43, 167, 293, 101, 109, 2927, 2797]
private def bin50 (p : ℕ) : ℕ := firstDiv p [2113, 37, 1129, 4871, 179, 887567, 829, 43, 7951, 5647]
private def bin51 (p : ℕ) : ℕ := firstDiv p [37, 137, 31, 1013, 67, 43, 47, 59, 467, 139, 103, 193, 131]
private def bin52 (p : ℕ) : ℕ := firstDiv p [59, 307, 127, 2579, 619, 239, 1123, 197, 78437, 15737, 31, 97, 877]
private def bin53 (p : ℕ) : ℕ := firstDiv p [31, 1223, 21407, 3571, 10859, 53, 593, 79, 2083, 3623, 101]
private def bin54 (p : ℕ) : ℕ := firstDiv p [29101, 131, 71, 41, 5351, 193, 359, 59]
private def bin55 (p : ℕ) : ℕ := firstDiv p [1097, 43, 5237, 37, 113, 59]
private def bin56 (p : ℕ) : ℕ := firstDiv p [1987, 5153, 149, 113, 43, 6737, 389, 461, 31, 257, 23827, 47, 67, 137, 2137]
private def bin57 (p : ℕ) : ℕ := firstDiv p [59, 61007, 443, 107, 61, 31, 557, 163, 37, 677, 9439]
private def bin58 (p : ℕ) : ℕ := firstDiv p [83, 67, 8941, 59, 311, 31, 929, 196579, 137, 37, 113]
private def bin59 (p : ℕ) : ℕ := firstDiv p [41, 43, 37, 2383, 47507, 733, 191, 311]
private def bin60 (p : ℕ) : ℕ := firstDiv p [577, 83, 43, 1291, 43271, 797]
private def bin61 (p : ℕ) : ℕ := firstDiv p [61, 3449, 67, 59, 421, 9007, 71, 863, 57917]
private def bin62 (p : ℕ) : ℕ := firstDiv p [37, 157, 31, 1249, 1171, 40231, 191]
private def bin63 (p : ℕ) : ℕ := firstDiv p [1013, 79, 3691, 157, 53, 2243, 54101, 103, 97]
private def bin64 (p : ℕ) : ℕ := firstDiv p [193, 229, 283, 71, 199, 1327]
private def bin65 (p : ℕ) : ℕ := firstDiv p [37, 997, 107, 41, 499, 397]
private def bin66 (p : ℕ) : ℕ := firstDiv p [563, 401, 151, 31, 499, 2803, 67, 2549, 229]
private def bin67 (p : ℕ) : ℕ := firstDiv p [1619, 163, 479, 347, 83, 31, 151597, 953, 59]
private def bin68 (p : ℕ) : ℕ := firstDiv p [97, 53, 1871, 47, 661, 73, 58679, 313, 443867, 26627]
private def bin69 (p : ℕ) : ℕ := firstDiv p [89, 41, 31, 191, 569, 53, 73, 315613]
private def bin70 (p : ℕ) : ℕ := firstDiv p [67, 181, 74887, 3089, 499, 2293, 47, 61, 4003, 2953]
private def bin71 (p : ℕ) : ℕ := firstDiv p [4903, 907, 167, 11243, 89, 97, 353, 157, 461]
private def bin72 (p : ℕ) : ℕ := firstDiv p [409, 709, 53, 10069, 449, 137, 769, 41, 67, 2371]
private def bin73 (p : ℕ) : ℕ := firstDiv p [101, 881, 7537, 2039, 4729, 89, 769, 617, 53, 43, 191]
private def bin74 (p : ℕ) : ℕ := firstDiv p [83, 113, 271, 47, 647, 1013, 2693, 59, 37831, 25153, 40423, 653]
private def bin75 (p : ℕ) : ℕ := firstDiv p [43, 347731, 11863, 37, 1777]
private def bin76 (p : ℕ) : ℕ := firstDiv p [31, 433, 179, 47, 37, 43]
private def bin77 (p : ℕ) : ℕ := firstDiv p [157, 53, 691, 43, 103, 59]
private def bin78 (p : ℕ) : ℕ := firstDiv p [146647, 67, 31, 367, 211, 149, 281, 71, 163, 431]
private def bin79 (p : ℕ) : ℕ := firstDiv p [4643, 277, 1279, 31, 37, 43, 661, 271, 89]
private def bin80 (p : ℕ) : ℕ := firstDiv p [479, 14071, 3257, 6857, 109, 491, 991, 193, 41, 79, 1031, 433, 503, 37]
private def bin81 (p : ℕ) : ℕ := firstDiv p [9803, 39953, 47, 37, 4241, 43, 5911039, 7687]
private def bin82 (p : ℕ) : ℕ := firstDiv p [37, 109, 2383, 73, 31]
private def bin83 (p : ℕ) : ℕ := firstDiv p [41, 31, 173, 1531, 61, 10267]
private def bin84 (p : ℕ) : ℕ := firstDiv p [1531, 73, 269, 109, 74381]
private def bin85 (p : ℕ) : ℕ := firstDiv p [137, 43, 283, 13007, 829, 131]
private def bin86 (p : ℕ) : ℕ := firstDiv p [509, 71, 139, 43, 47, 137, 311, 131, 8117, 67]
private def bin87 (p : ℕ) : ℕ := firstDiv p [419, 317, 53, 167, 1009, 557, 20753, 83, 4201, 71, 3217]
private def bin88 (p : ℕ) : ℕ := firstDiv p [83, 449, 47, 271, 31, 2459, 229, 587, 223, 433, 103, 199, 58679, 4133]
private def bin89 (p : ℕ) : ℕ := firstDiv p [61, 97, 19571, 83, 31, 9439]
private def bin90 (p : ℕ) : ℕ := firstDiv p [71, 433, 229, 3089, 31, 67]
private def bin91 (p : ℕ) : ℕ := firstDiv p [43, 37, 139, 31, 101, 61, 1733, 1607, 41, 5507, 8699, 827, 787, 1583, 3137]
private def bin92 (p : ℕ) : ℕ := firstDiv p [97, 761, 1063, 47, 109, 4451, 677, 7027, 269]
private def bin93 (p : ℕ) : ℕ := firstDiv p [257, 43, 49409, 1033, 5857, 379, 137, 89]
private def bin94 (p : ℕ) : ℕ := firstDiv p [109, 101, 61, 467, 163, 71, 1109, 149, 3833, 337, 223]
private def bin95 (p : ℕ) : ℕ := firstDiv p [31, 743, 2917, 25097, 67, 130811, 43987, 2137, 4201, 173, 10861, 3389]
private def bin96 (p : ℕ) : ℕ := firstDiv p [883, 167, 17957, 1873, 28627, 193811, 389]
private def bin97 (p : ℕ) : ℕ := firstDiv p [541, 356173, 7949, 12757, 1873, 11069, 1523, 61]
private def bin98 (p : ℕ) : ℕ := firstDiv p [227, 97, 67, 179, 4603, 47, 37, 127, 149]
private def bin99 (p : ℕ) : ℕ := firstDiv p [421, 2659, 59, 67, 313, 607, 281, 541, 64927]
private def bin100 (p : ℕ) : ℕ := firstDiv p [53, 83, 1321, 277, 1993, 1307, 179, 98507, 71]
private def bin101 (p : ℕ) : ℕ := firstDiv p [113, 887, 41, 976513, 571, 199, 31, 1171, 53, 47, 394039, 73]
private def bin102 (p : ℕ) : ℕ := firstDiv p [31, 61, 354439, 227, 6089, 2557, 113, 15439]
private def bin103 (p : ℕ) : ℕ := firstDiv p [47, 13331, 199, 83, 349, 109, 4013, 2381, 491]
private def bin104 (p : ℕ) : ℕ := firstDiv p [59, 1229, 37, 71, 997, 1747, 97]
private def bin105 (p : ℕ) : ℕ := firstDiv p [41, 20333, 89, 101, 163, 6173, 34429, 1811, 43]
private def bin106 (p : ℕ) : ℕ := firstDiv p [167, 277, 97, 16661, 191, 101, 127]
private def bin107 (p : ℕ) : ℕ := firstDiv p [59, 31, 113, 509, 43, 349, 9281, 71, 1321, 89]
private def bin108 (p : ℕ) : ℕ := firstDiv p [31, 683, 57329, 21433, 193, 22619, 4703, 2281]
private def bin109 (p : ℕ) : ℕ := firstDiv p [53, 3659, 109, 163, 79, 124823, 37, 317, 3631, 2749]
private def bin110 (p : ℕ) : ℕ := firstDiv p [113]
private def bin111 (p : ℕ) : ℕ := firstDiv p [41, 53, 109, 137, 97, 431, 709, 937, 1483, 58067, 383, 3137, 991, 349, 89, 71, 47, 31]
private def bin112 (p : ℕ) : ℕ := firstDiv p [431, 101, 167, 439, 281, 97, 10163, 491]
private def bin113 (p : ℕ) : ℕ := firstDiv p [43, 4567, 53, 127, 12781, 439, 449, 593, 37, 73951]
private def bin114 (p : ℕ) : ℕ := firstDiv p [2081, 151, 79, 43, 2267, 1171, 179, 311, 967, 271, 4201, 12239]
private def bin115 (p : ℕ) : ℕ := firstDiv p [31, 43, 6571]
private def bin116 (p : ℕ) : ℕ := firstDiv p [1289, 269, 79, 37, 541, 43, 1033, 71, 53, 59]
private def bin117 (p : ℕ) : ℕ := firstDiv p [2531, 5051, 31, 151, 24223, 61, 41, 11821]
private def bin118 (p : ℕ) : ℕ := firstDiv p [31, 59, 91823, 103, 1091, 337, 8629, 14173, 4643, 101]
private def bin119 (p : ℕ) : ℕ := firstDiv p [2153, 59, 41, 233, 37, 929]
private def bin120 (p : ℕ) : ℕ := firstDiv p [47, 9241, 149, 31, 67, 3089, 113, 157]
private def bin121 (p : ℕ) : ℕ := firstDiv p [53, 643, 83, 127, 47, 167, 317, 599, 18899]
private def bin122 (p : ℕ) : ℕ := firstDiv p [31, 97, 691, 157, 1423, 199, 881, 487, 241, 18097, 101, 113, 59, 1061, 193, 131]
private def bin123 (p : ℕ) : ℕ := firstDiv p [59, 43, 101, 67, 109, 853, 1217, 4283, 27823, 3539]
private def bin124 (p : ℕ) : ℕ := firstDiv p [47, 1709, 277, 17293, 353]
private def bin125 (p : ℕ) : ℕ := firstDiv p [13789, 739, 127, 191, 149, 5179, 5113]
private def bin126 (p : ℕ) : ℕ := firstDiv p [71, 19289, 101, 31, 41, 241, 97]
private def bin127 (p : ℕ) : ℕ := firstDiv p [2753, 20789, 431, 2029]
private def bin128 (p : ℕ) : ℕ := firstDiv p [61, 1009, 937, 6547, 43, 107, 31, 67, 41, 271]
private def bin129 (p : ℕ) : ℕ := firstDiv p [281, 773, 179, 89, 263, 257, 151, 5197]
private def bin130 (p : ℕ) : ℕ := firstDiv p [41, 181, 43, 149, 8819, 12601, 677, 395093, 195709, 37]
private def bin131 (p : ℕ) : ℕ := firstDiv p [181, 157, 379, 4093, 103, 47, 22643, 3659]
private def bin132 (p : ℕ) : ℕ := firstDiv p [199, 5441, 191, 463, 79, 677, 61, 71, 31]
private def bin133 (p : ℕ) : ℕ := firstDiv p [101, 1031, 100361, 53, 73, 41, 120863, 1489, 48121]
private def bin134 (p : ℕ) : ℕ := firstDiv p [3359, 991, 127, 53, 2861, 563, 61, 13367]
private def bin135 (p : ℕ) : ℕ := firstDiv p [59, 137, 31, 97, 383, 409, 3079, 439, 457, 443, 89]
private def bin136 (p : ℕ) : ℕ := firstDiv p [47, 79, 43, 349, 137, 281, 37, 83, 389]
private def bin137 (p : ℕ) : ℕ := firstDiv p [29023, 79, 277, 1123, 3571, 907, 89]
private def bin138 (p : ℕ) : ℕ := firstDiv p [61, 47, 43, 41]
private def bin139 (p : ℕ) : ℕ := firstDiv p [331, 53, 173, 281, 113]
private def bin140 (p : ℕ) : ℕ := firstDiv p [67, 71, 47, 919, 153407, 31, 491, 4903, 541, 769, 2647, 113, 58733, 61, 3229, 1935743]
private def bin141 (p : ℕ) : ℕ := firstDiv p [17581, 919, 337, 79, 41, 12503, 191, 47]
private def bin142 (p : ℕ) : ℕ := firstDiv p [20347, 67, 24023, 863]
private def bin143 (p : ℕ) : ℕ := firstDiv p [73, 229, 3299, 67, 7607, 373, 307, 11779]
private def bin144 (p : ℕ) : ℕ := firstDiv p [61, 31, 461, 127, 47, 2801, 41, 33161, 107, 11981, 71]
private def bin145 (p : ℕ) : ℕ := firstDiv p [109, 31, 1327, 47, 7417, 419, 571, 5347, 1087, 1279, 139, 53, 4861, 467]
private def bin146 (p : ℕ) : ℕ := firstDiv p [199, 89, 31, 313, 337, 139, 51043, 53]
private def bin147 (p : ℕ) : ℕ := firstDiv p [61, 47, 31, 211, 40903, 431, 823, 167, 3803, 76423]
private def bin148 (p : ℕ) : ℕ := firstDiv p [1033, 41, 53, 4129, 114769, 43, 47, 89, 173, 101, 823]
private def bin149 (p : ℕ) : ℕ := firstDiv p [3989, 43, 11279, 1571, 151, 41, 113, 29947, 192121]
private def bin150 (p : ℕ) : ℕ := firstDiv p [59, 89, 73, 431, 47, 2477, 257, 57457, 37, 1217977]
private def bin151 (p : ℕ) : ℕ := firstDiv p [53, 61, 2129, 229, 70571, 113, 13513, 149, 277, 41, 71, 137, 751]
private def bin152 (p : ℕ) : ℕ := firstDiv p [79, 1367, 5059, 73, 5927, 1087, 47]
private def bin153 (p : ℕ) : ℕ := firstDiv p [31, 59, 641, 53, 577]
private def bin154 (p : ℕ) : ℕ := firstDiv p [71, 31, 149, 643, 313, 352357, 307, 523, 347981, 47, 823, 1307]
private def bin155 (p : ℕ) : ℕ := firstDiv p [41, 37, 71, 31, 1129, 211, 1699, 197, 1307, 109, 27809, 47, 3313, 5779, 107, 173, 73, 59]
private def bin156 (p : ℕ) : ℕ := firstDiv p [127, 2351, 373, 47, 137, 37, 43]
private def bin157 (p : ℕ) : ℕ := firstDiv p [59, 227, 101, 62983, 67, 53, 97, 211, 139, 433, 31]
private def bin158 (p : ℕ) : ℕ := firstDiv p [31, 47, 4517, 41, 73, 347, 479, 43, 751, 53, 10369]
private def bin159 (p : ℕ) : ℕ := firstDiv p [31, 37, 27953, 43, 19543, 2523949]
private def bin160 (p : ℕ) : ℕ := firstDiv p [20897, 97, 7019, 37, 6029, 821, 127, 191, 233]
private def bin161 (p : ℕ) : ℕ := firstDiv p [41, 173, 2411, 661, 1151, 73, 509, 67, 167]
private def bin162 (p : ℕ) : ℕ := firstDiv p [53, 43, 1867, 433, 173, 41, 349, 401, 89]
private def bin163 (p : ℕ) : ℕ := firstDiv p [61, 797, 1031, 239, 37, 1697, 263, 31]
private def bin164 (p : ℕ) : ℕ := firstDiv p [127, 15287, 149, 233, 1511, 83, 61, 5519, 223, 6329, 431, 2797]
private def bin165 (p : ℕ) : ℕ := firstDiv p [31, 271, 33773, 3109, 307, 179, 787, 37, 97, 281, 401]
private def bin166 (p : ℕ) : ℕ := firstDiv p [353, 157, 131, 59, 4051, 2339]
private def bin167 (p : ℕ) : ℕ := firstDiv p [41, 79, 47, 101, 661, 181, 59, 683, 89, 281, 1997, 4824581]
private def bin168 (p : ℕ) : ℕ := firstDiv p [47, 59, 79, 223, 37, 41, 10271, 71, 821, 127, 77863]
private def bin169 (p : ℕ) : ℕ := firstDiv p [271, 71, 5197, 107, 127, 7027, 641, 677, 7213]
private def bin170 (p : ℕ) : ℕ := firstDiv p [41, 773, 223, 13339, 61, 3491, 173, 31]
private def bin171 (p : ℕ) : ℕ := firstDiv p [881, 14447, 41609, 761, 421, 137, 43, 677, 97, 59, 997, 3251, 2297]
private def bin172 (p : ℕ) : ℕ := firstDiv p [61, 37, 79, 45433, 59, 43, 131]
private def bin173 (p : ℕ) : ℕ := firstDiv p [33601, 67, 331, 59, 409, 41, 4159, 5521, 167, 659]
private def bin174 (p : ℕ) : ℕ := firstDiv p [89, 3463, 977, 23039, 4421, 131, 5879, 137, 1583, 67, 53, 401]
private def bin175 (p : ℕ) : ℕ := firstDiv p [1151, 373, 457, 139, 79, 41]
private def bin176 (p : ℕ) : ℕ := firstDiv p [43, 131, 5279, 1109, 41, 5701, 71, 79, 3677]
private def bin177 (p : ℕ) : ℕ := firstDiv p [43, 257, 59, 71, 1181, 61, 89, 229, 79, 31, 127, 73]
private def bin178 (p : ℕ) : ℕ := firstDiv p [311, 211, 18583, 193, 373, 163, 73]
private def bin179 (p : ℕ) : ℕ := firstDiv p [67, 61, 31, 2557, 1381, 181, 37, 173]
private def bin180 (p : ℕ) : ℕ := firstDiv p [89, 37, 35491, 43, 22159, 647, 273073, 73, 113, 4297, 5689]
private def bin181 (p : ℕ) : ℕ := firstDiv p [31, 103, 59, 643, 191, 37, 53, 19219, 739, 313]
private def bin182 (p : ℕ) : ℕ := firstDiv p [37, 89, 71, 967, 59, 2293, 709, 41, 179, 359, 719, 131, 547]
private def bin183 (p : ℕ) : ℕ := firstDiv p [71, 149, 181, 1723, 349, 5839, 137, 43, 202777]
private def bin184 (p : ℕ) : ℕ := firstDiv p [43, 2383, 83, 6581, 31, 67, 18719, 461]
private def bin185 (p : ℕ) : ℕ := firstDiv p [41, 31, 149, 101, 419, 167]
private def bin186 (p : ℕ) : ℕ := firstDiv p [41, 131, 353, 37, 89, 15461, 479, 853, 61, 103, 79, 659]
private def bin187 (p : ℕ) : ℕ := firstDiv p [47, 47387, 149, 67, 83, 11351, 163, 859]
private def bin188 (p : ℕ) : ℕ := firstDiv p [241, 4447, 97, 47, 89, 45853, 31, 197, 5639, 613, 71, 353]
private def bin189 (p : ℕ) : ℕ := firstDiv p [71, 199, 43, 4217, 191, 61, 1223, 941, 1039, 1579, 269]
private def bin190 (p : ℕ) : ℕ := firstDiv p [647, 10093, 61, 89, 4211, 53, 59, 67, 2671, 1231, 51487]
private def bin191 (p : ℕ) : ℕ := firstDiv p [83, 27827, 113, 47, 71, 6551, 239, 293, 887, 5153, 163]
private def bin192 (p : ℕ) : ℕ := firstDiv p [43, 127, 857, 53]
private def bin193 (p : ℕ) : ℕ := firstDiv p [449, 37, 3457, 521, 1361, 367, 8089]
private def bin194 (p : ℕ) : ℕ := firstDiv p [229, 173, 179, 24169, 5527, 79, 69127, 37, 15641]
private def bin195 (p : ℕ) : ℕ := firstDiv p [37, 89, 11633, 88747, 487, 71]
private def bin196 (p : ℕ) : ℕ := firstDiv p [41, 541, 1301, 2143, 149, 8429, 44453, 32801, 2389]
private def bin197 (p : ℕ) : ℕ := firstDiv p [31, 83, 547, 113, 227, 1097, 153701, 71, 181, 41, 3517, 47, 211, 36683, 2053]
private def bin198 (p : ℕ) : ℕ := firstDiv p [12011, 149, 367, 379, 59, 233, 2731, 37]
private def bin199 (p : ℕ) : ℕ := firstDiv p [37, 61, 1511, 127, 509, 13691, 28603, 31, 103]
private def bin200 (p : ℕ) : ℕ := firstDiv p [41, 47, 31883, 127, 43, 31, 61, 421, 6947, 1549, 8377, 1307]
private def bin201 (p : ℕ) : ℕ := firstDiv p [31, 83, 1087, 9013, 239, 229, 487, 53, 73, 311]
private def bin202 (p : ℕ) : ℕ := firstDiv p [37, 43, 29209, 491, 31, 131]
private def bin203 (p : ℕ) : ℕ := firstDiv p [571, 293, 83, 700109, 127, 449, 47, 283, 199, 349]
private def bin204 (p : ℕ) : ℕ := firstDiv p [31, 97, 223, 79, 1367, 37, 6529, 631]
private def bin205 (p : ℕ) : ℕ := firstDiv p [15299, 157, 19991, 1237, 1483, 14303, 4057, 823, 1301]
private def bin206 (p : ℕ) : ℕ := firstDiv p [139, 501131, 2647, 401, 3169, 109, 1361, 647, 433, 193, 13291]
private def bin207 (p : ℕ) : ℕ := firstDiv p [41, 43, 1873, 821, 89, 857, 107, 101, 263]
private def bin208 (p : ℕ) : ℕ := firstDiv p [31, 1913, 389, 211, 113, 271, 257, 571]
private def bin209 (p : ℕ) : ℕ := firstDiv p [313, 277, 2539, 383, 173, 6481, 3229, 31, 457]
private def bin210 (p : ℕ) : ℕ := firstDiv p [523, 89, 367, 461, 71, 409, 41, 67, 347]
private def bin211 (p : ℕ) : ℕ := firstDiv p [61, 43, 1531, 71, 101, 191, 113, 149, 1423]
private def bin212 (p : ℕ) : ℕ := firstDiv p [97, 421, 3833, 151, 2503, 23761, 41, 83, 107]
private def bin213 (p : ℕ) : ℕ := firstDiv p [181, 241, 59, 45341, 37, 15601, 313, 83, 2137, 28559]
private def bin214 (p : ℕ) : ℕ := firstDiv p [5273, 61, 252691]
private def bin215 (p : ℕ) : ℕ := firstDiv p [67, 41, 37, 179, 5167, 53, 97]
private def bin216 (p : ℕ) : ℕ := firstDiv p [41, 431, 6067, 43, 137, 149, 83903]
private def bin217 (p : ℕ) : ℕ := firstDiv p [67, 186041, 76777, 168409, 524389, 449, 71, 31, 61, 1619, 1609, 2393, 1171]
private def bin218 (p : ℕ) : ℕ := firstDiv p [383, 373, 1531, 769, 181, 43, 2971, 1481, 103]
private def bin219 (p : ℕ) : ℕ := firstDiv p [79, 1567, 71, 1021, 37, 593, 1091, 53281]
private def bin220 (p : ℕ) : ℕ := firstDiv p [281, 1657, 2683, 61, 337, 9137, 101, 8179, 1453]
private def bin221 (p : ℕ) : ℕ := firstDiv p [83, 149, 97, 241, 27617, 7841, 59, 239]
private def bin222 (p : ℕ) : ℕ := firstDiv p [31, 22369, 37, 2729]
private def bin223 (p : ℕ) : ℕ := firstDiv p [31, 59, 13721, 23531, 359, 727, 67, 43]
private def bin224 (p : ℕ) : ℕ := firstDiv p [31, 1811, 617, 37, 59393, 8893, 10193, 523, 101, 59]
private def bin225 (p : ℕ) : ℕ := firstDiv p [37, 53, 2003, 71, 269, 3911, 13367, 149, 97, 41969, 89, 3659]
private def bin226 (p : ℕ) : ℕ := firstDiv p [58657, 31, 37, 3301, 6373]
private def bin227 (p : ℕ) : ℕ := firstDiv p [37, 113, 253273, 73, 2843, 617, 661, 97, 79, 2347, 11393, 71, 24151, 10531]
private def bin228 (p : ℕ) : ℕ := firstDiv p [31, 1847, 1741, 191, 397, 71, 7817, 47, 179, 10501, 83]
private def bin229 (p : ℕ) : ℕ := firstDiv p [157, 389, 5861, 79]
private def bin230 (p : ℕ) : ℕ := firstDiv p [317, 59, 31, 71, 109, 45497, 239, 103, 149, 73, 43, 1031, 113]
private def bin231 (p : ℕ) : ℕ := firstDiv p [37, 12119, 227, 1021, 2477, 191, 2389, 373, 2347, 103, 13963, 53]
private def bin232 (p : ℕ) : ℕ := firstDiv p [137, 1213, 6199, 47, 281, 149, 83, 199, 1039]
private def bin233 (p : ℕ) : ℕ := firstDiv p [79, 195593, 2347, 8161, 409, 53, 31, 89, 1721, 487]
private def bin234 (p : ℕ) : ℕ := firstDiv p [233, 197, 83, 97, 53, 6343, 36083, 4229, 61, 89, 73, 349, 991]
private def bin235 (p : ℕ) : ℕ := firstDiv p [887, 139, 839, 947, 193, 31, 41, 73, 37, 1493, 79, 223]
private def bin236 (p : ℕ) : ℕ := firstDiv p [59, 107, 41, 18041, 317, 304099, 3923, 271, 83, 43, 4271, 953]
private def bin237 (p : ℕ) : ℕ := firstDiv p [127, 31, 113, 43, 139, 1973, 457, 37, 821, 2467, 24481, 61, 2237, 107, 547]
private def bin238 (p : ℕ) : ℕ := firstDiv p [661, 41, 3209, 71, 239, 43]
private def bin239 (p : ℕ) : ℕ := firstDiv p [67, 37, 2153, 10459, 163, 1447, 131203, 53, 23357, 71, 1999, 31, 2293, 15601]
private def bin240 (p : ℕ) : ℕ := firstDiv p [37, 31, 241, 373, 66403, 29311, 5153, 43]
private def bin241 (p : ℕ) : ℕ := firstDiv p [12007, 1187, 131, 89, 31, 41, 59, 509, 1087]
private def bin242 (p : ℕ) : ℕ := firstDiv p [829, 59, 521]
private def bin243 (p : ℕ) : ℕ := firstDiv p [16673, 38039, 31, 13627, 43, 67931, 1877, 61]
private def bin244 (p : ℕ) : ℕ := firstDiv p [3049, 1447, 137, 136739]
private def bin245 (p : ℕ) : ℕ := firstDiv p [4643, 14923, 83, 349313, 109, 31, 787, 97, 2927, 139, 61, 383]
private def bin246 (p : ℕ) : ℕ := firstDiv p [31, 89, 277, 83, 1879, 43, 41, 577, 217337, 983, 181, 53, 433]
private def bin247 (p : ℕ) : ℕ := firstDiv p [71, 83, 139, 10889, 137, 101, 1063, 59, 253153, 239]
private def bin248 (p : ℕ) : ℕ := firstDiv p [67, 617, 56957, 97, 307, 293, 958289, 42643]
private def bin249 (p : ℕ) : ℕ := firstDiv p [199, 31, 263, 3389, 271, 47, 239, 43]
private def divisor (p : ℕ) : ℕ :=
  if p%3=0 then 3 else
  if p%5=0 then 5 else
  if p%7=0 then 7 else
  if p%11=0 then 11 else
  if p%13=0 then 13 else
  if p%17=0 then 17 else
  if p%19=0 then 19 else
  if p%23=0 then 23 else
  if p%29=0 then 29 else
  let h := p%251
  if h < 125 then (if h < 62 then (if h < 31 then (if h < 15 then (if h < 7 then (if h < 3 then (if h < 1 then (bin0 p) else (if h < 2 then (bin1 p) else (bin2 p))) else (if h < 5 then (if h < 4 then (bin3 p) else (bin4 p)) else (if h < 6 then (bin5 p) else (bin6 p)))) else (if h < 11 then (if h < 9 then (if h < 8 then (bin7 p) else (bin8 p)) else (if h < 10 then (bin9 p) else (bin10 p))) else (if h < 13 then (if h < 12 then (bin11 p) else (bin12 p)) else (if h < 14 then (bin13 p) else (bin14 p))))) else (if h < 23 then (if h < 19 then (if h < 17 then (if h < 16 then (bin15 p) else (bin16 p)) else (if h < 18 then (bin17 p) else (bin18 p))) else (if h < 21 then (if h < 20 then (bin19 p) else (bin20 p)) else (if h < 22 then (bin21 p) else (bin22 p)))) else (if h < 27 then (if h < 25 then (if h < 24 then (bin23 p) else (bin24 p)) else (if h < 26 then (bin25 p) else (bin26 p))) else (if h < 29 then (if h < 28 then (bin27 p) else (bin28 p)) else (if h < 30 then (bin29 p) else (bin30 p)))))) else (if h < 46 then (if h < 38 then (if h < 34 then (if h < 32 then (bin31 p) else (if h < 33 then (bin32 p) else (bin33 p))) else (if h < 36 then (if h < 35 then (bin34 p) else (bin35 p)) else (if h < 37 then (bin36 p) else (bin37 p)))) else (if h < 42 then (if h < 40 then (if h < 39 then (bin38 p) else (bin39 p)) else (if h < 41 then (bin40 p) else (bin41 p))) else (if h < 44 then (if h < 43 then (bin42 p) else (bin43 p)) else (if h < 45 then (bin44 p) else (bin45 p))))) else (if h < 54 then (if h < 50 then (if h < 48 then (if h < 47 then (bin46 p) else (bin47 p)) else (if h < 49 then (bin48 p) else (bin49 p))) else (if h < 52 then (if h < 51 then (bin50 p) else (bin51 p)) else (if h < 53 then (bin52 p) else (bin53 p)))) else (if h < 58 then (if h < 56 then (if h < 55 then (bin54 p) else (bin55 p)) else (if h < 57 then (bin56 p) else (bin57 p))) else (if h < 60 then (if h < 59 then (bin58 p) else (bin59 p)) else (if h < 61 then (bin60 p) else (bin61 p))))))) else (if h < 93 then (if h < 77 then (if h < 69 then (if h < 65 then (if h < 63 then (bin62 p) else (if h < 64 then (bin63 p) else (bin64 p))) else (if h < 67 then (if h < 66 then (bin65 p) else (bin66 p)) else (if h < 68 then (bin67 p) else (bin68 p)))) else (if h < 73 then (if h < 71 then (if h < 70 then (bin69 p) else (bin70 p)) else (if h < 72 then (bin71 p) else (bin72 p))) else (if h < 75 then (if h < 74 then (bin73 p) else (bin74 p)) else (if h < 76 then (bin75 p) else (bin76 p))))) else (if h < 85 then (if h < 81 then (if h < 79 then (if h < 78 then (bin77 p) else (bin78 p)) else (if h < 80 then (bin79 p) else (bin80 p))) else (if h < 83 then (if h < 82 then (bin81 p) else (bin82 p)) else (if h < 84 then (bin83 p) else (bin84 p)))) else (if h < 89 then (if h < 87 then (if h < 86 then (bin85 p) else (bin86 p)) else (if h < 88 then (bin87 p) else (bin88 p))) else (if h < 91 then (if h < 90 then (bin89 p) else (bin90 p)) else (if h < 92 then (bin91 p) else (bin92 p)))))) else (if h < 109 then (if h < 101 then (if h < 97 then (if h < 95 then (if h < 94 then (bin93 p) else (bin94 p)) else (if h < 96 then (bin95 p) else (bin96 p))) else (if h < 99 then (if h < 98 then (bin97 p) else (bin98 p)) else (if h < 100 then (bin99 p) else (bin100 p)))) else (if h < 105 then (if h < 103 then (if h < 102 then (bin101 p) else (bin102 p)) else (if h < 104 then (bin103 p) else (bin104 p))) else (if h < 107 then (if h < 106 then (bin105 p) else (bin106 p)) else (if h < 108 then (bin107 p) else (bin108 p))))) else (if h < 117 then (if h < 113 then (if h < 111 then (if h < 110 then (bin109 p) else (bin110 p)) else (if h < 112 then (bin111 p) else (bin112 p))) else (if h < 115 then (if h < 114 then (bin113 p) else (bin114 p)) else (if h < 116 then (bin115 p) else (bin116 p)))) else (if h < 121 then (if h < 119 then (if h < 118 then (bin117 p) else (bin118 p)) else (if h < 120 then (bin119 p) else (bin120 p))) else (if h < 123 then (if h < 122 then (bin121 p) else (bin122 p)) else (if h < 124 then (bin123 p) else (bin124 p)))))))) else (if h < 188 then (if h < 156 then (if h < 140 then (if h < 132 then (if h < 128 then (if h < 126 then (bin125 p) else (if h < 127 then (bin126 p) else (bin127 p))) else (if h < 130 then (if h < 129 then (bin128 p) else (bin129 p)) else (if h < 131 then (bin130 p) else (bin131 p)))) else (if h < 136 then (if h < 134 then (if h < 133 then (bin132 p) else (bin133 p)) else (if h < 135 then (bin134 p) else (bin135 p))) else (if h < 138 then (if h < 137 then (bin136 p) else (bin137 p)) else (if h < 139 then (bin138 p) else (bin139 p))))) else (if h < 148 then (if h < 144 then (if h < 142 then (if h < 141 then (bin140 p) else (bin141 p)) else (if h < 143 then (bin142 p) else (bin143 p))) else (if h < 146 then (if h < 145 then (bin144 p) else (bin145 p)) else (if h < 147 then (bin146 p) else (bin147 p)))) else (if h < 152 then (if h < 150 then (if h < 149 then (bin148 p) else (bin149 p)) else (if h < 151 then (bin150 p) else (bin151 p))) else (if h < 154 then (if h < 153 then (bin152 p) else (bin153 p)) else (if h < 155 then (bin154 p) else (bin155 p)))))) else (if h < 172 then (if h < 164 then (if h < 160 then (if h < 158 then (if h < 157 then (bin156 p) else (bin157 p)) else (if h < 159 then (bin158 p) else (bin159 p))) else (if h < 162 then (if h < 161 then (bin160 p) else (bin161 p)) else (if h < 163 then (bin162 p) else (bin163 p)))) else (if h < 168 then (if h < 166 then (if h < 165 then (bin164 p) else (bin165 p)) else (if h < 167 then (bin166 p) else (bin167 p))) else (if h < 170 then (if h < 169 then (bin168 p) else (bin169 p)) else (if h < 171 then (bin170 p) else (bin171 p))))) else (if h < 180 then (if h < 176 then (if h < 174 then (if h < 173 then (bin172 p) else (bin173 p)) else (if h < 175 then (bin174 p) else (bin175 p))) else (if h < 178 then (if h < 177 then (bin176 p) else (bin177 p)) else (if h < 179 then (bin178 p) else (bin179 p)))) else (if h < 184 then (if h < 182 then (if h < 181 then (bin180 p) else (bin181 p)) else (if h < 183 then (bin182 p) else (bin183 p))) else (if h < 186 then (if h < 185 then (bin184 p) else (bin185 p)) else (if h < 187 then (bin186 p) else (bin187 p))))))) else (if h < 219 then (if h < 203 then (if h < 195 then (if h < 191 then (if h < 189 then (bin188 p) else (if h < 190 then (bin189 p) else (bin190 p))) else (if h < 193 then (if h < 192 then (bin191 p) else (bin192 p)) else (if h < 194 then (bin193 p) else (bin194 p)))) else (if h < 199 then (if h < 197 then (if h < 196 then (bin195 p) else (bin196 p)) else (if h < 198 then (bin197 p) else (bin198 p))) else (if h < 201 then (if h < 200 then (bin199 p) else (bin200 p)) else (if h < 202 then (bin201 p) else (bin202 p))))) else (if h < 211 then (if h < 207 then (if h < 205 then (if h < 204 then (bin203 p) else (bin204 p)) else (if h < 206 then (bin205 p) else (bin206 p))) else (if h < 209 then (if h < 208 then (bin207 p) else (bin208 p)) else (if h < 210 then (bin209 p) else (bin210 p)))) else (if h < 215 then (if h < 213 then (if h < 212 then (bin211 p) else (bin212 p)) else (if h < 214 then (bin213 p) else (bin214 p))) else (if h < 217 then (if h < 216 then (bin215 p) else (bin216 p)) else (if h < 218 then (bin217 p) else (bin218 p)))))) else (if h < 235 then (if h < 227 then (if h < 223 then (if h < 221 then (if h < 220 then (bin219 p) else (bin220 p)) else (if h < 222 then (bin221 p) else (bin222 p))) else (if h < 225 then (if h < 224 then (bin223 p) else (bin224 p)) else (if h < 226 then (bin225 p) else (bin226 p)))) else (if h < 231 then (if h < 229 then (if h < 228 then (bin227 p) else (bin228 p)) else (if h < 230 then (bin229 p) else (bin230 p))) else (if h < 233 then (if h < 232 then (bin231 p) else (bin232 p)) else (if h < 234 then (bin233 p) else (bin234 p))))) else (if h < 243 then (if h < 239 then (if h < 237 then (if h < 236 then (bin235 p) else (bin236 p)) else (if h < 238 then (bin237 p) else (bin238 p))) else (if h < 241 then (if h < 240 then (bin239 p) else (bin240 p)) else (if h < 242 then (bin241 p) else (bin242 p)))) else (if h < 247 then (if h < 245 then (if h < 244 then (bin243 p) else (bin244 p)) else (if h < 246 then (bin245 p) else (bin246 p))) else (if h < 249 then (if h < 248 then (bin247 p) else (bin248 p)) else (if h < 250 then (bin249 p) else (1))))))))

private def knownComposite (n : ℕ) : Bool := properFactor n (divisor n)

private def jump (p : ℕ) : ℕ :=
  if knownComposite (2*p-1) then
    if knownComposite (4*p-1) then
      if knownComposite (6*p-1) then 4 else 3
    else 2
  else 1

private theorem next_dyadic {R : Finset ℕ} {O F : List ℕ} {N t p i d : ℕ}
    (s : Feasible R O N (9*O.prod) (2^t)) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q)
    (hf : (d,F) ∈ splits O) (eq : p+1=2^i*d) :
    Feasible (R.erase p) (p::F.reverse) (p+1) (9*(p::F.reverse).prod) (2^(t+((p+1)/d).log2)) := by
  have x := next_state s hp least hf eq
  have dd : 0 < d := by
    by_contra! h
    have hz : d=0 := by omega
    simp [hz] at eq
  have eqi : ((p+1)/d).log2 = i := by rw [eq,Nat.mul_div_cancel _ dd, Nat.log2_two_pow]
  rw [eqi]
  have perm : (p::F).Perm (p::F.reverse) := List.Perm.cons p (List.reverse_perm F).symm
  have prodEq := perm.prod_eq
  have scaleA : 9*O.prod*p = d*(9*(p::F.reverse).prod) := by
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

private def Dead (N t : ℕ) (O : List ℕ) : Prop := ∀ R : Finset ℕ, ¬ Feasible R O N (9*O.prod) (2^t)

private theorem shape_no_internal {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ}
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

private theorem weight_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ weight p := by
  have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold weight
  rw [le_div_iff₀ (by linarith)]
  linarith

private theorem jump_pos (p : ℕ) : 1 ≤ jump p := by
  unfold jump
  repeat' split
  all_goals decide

private theorem jump_excludes (p j : ℕ) (hj : 1 ≤ j) (lt : j < jump p) :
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

private theorem edge_floor {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (rgt : 3<r) (qgt : 3<q)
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

private def chainWeight (p : ℕ) : ℚ := (1+1/(p:ℚ))*weight (2*jump p*p-1)

private theorem jump_floor {p : ℕ} (hp : 2 ≤ p) : 2*p-1 ≤ 2*jump p*p-1 := by
  have h := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 (jump_pos p))
  omega

private theorem chain_le {p : ℕ} (hp : 2 ≤ p) : chainWeight p ≤ weight p := by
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

private theorem chain_base {p : ℕ} (hp : 2 ≤ p) : 1+1/(p:ℚ) ≤ chainWeight p := by
  have h := jump_floor hp
  have w := weight_one (show 2 ≤ 2*jump p*p-1 by omega)
  exact le_mul_of_one_le_right (by positivity) w

private theorem chain_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ chainWeight p :=
  (le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/(p:ℚ))).trans (chain_base hp)

private theorem chain_step {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (qgt : 3<q)
    (pgt : 3<p) (hd : q ∣ p+1) : (1+1/(q:ℚ))*chainWeight p ≤ chainWeight q := by
  have lo := edge_floor hq hp qgt pgt hd
  have elementary := jump_floor hq.two_le
  exact mul_le_mul_of_nonneg_left ((chain_le hp.two_le).trans (B_anti (by omega) lo)) (by positivity)

private theorem chain_ratio {p : ℕ} (hp : 2 ≤ p) :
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

private theorem roots_bound {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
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

private abbrev Entry := ℕ × ℕ × List ℕ × ℕ

private def gather (f : ℕ → List ℕ → Option (List Entry)) (H : ℕ) (O : List ℕ) : ℕ → List ℕ → Option (List Entry) :=
  List.rec (motive := fun _ : List ℕ => ℕ → List ℕ → Option (List Entry)) f
    (fun c _ recur d kept => do
      let left ← recur d (c::kept)
      if H < 2*(c*d) then return left
      let right ← recur (c*d) kept
      return left ++ right) O

private theorem gather_step (f : ℕ → List ℕ → Option (List Entry)) (H c : ℕ) (cs : List ℕ) (d : ℕ) (kept : List ℕ) :
    gather f H (c::cs) d kept = (do
      let left ← gather f H cs d (c::kept)
      if H < 2*(c*d) then return left
      let right ← gather f H cs (c*d) kept
      return left ++ right) := rfl

private theorem gather_sound {f : ℕ → List ℕ → Option (List Entry)} {H : ℕ} :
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

private theorem gather_agree {f : ℕ → List ℕ → Option (List Entry)} (H : ℕ)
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

private theorem weight_list (qs : List ℕ) (ok : ∀ q ∈ qs, 2 ≤ q) :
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

private theorem weight_quotient (qs : List ℕ) (ok : ∀ q ∈ qs, 2 ≤ q) :
    (qs.map chainWeight).prod =
      (((qs.map (fun q => jump q*(q+1))).prod : ℕ) : ℚ) / (((qs.map (fun q => jump q*q-1)).prod : ℕ) : ℚ) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hp := ok q (by simp)
    have rest := ih (fun z hz => ok z (List.mem_cons_of_mem q hz))
    simp only [List.map_cons,List.prod_cons,rest,chain_ratio hp,Nat.cast_mul]
    rw [div_mul_div_comm]

private theorem reach_numbers {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (qs : List ℕ) (cp : ∀ q ∈ qs, 2 ≤ q)
    (cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → q ∈ qs) :
    (2^43*A*(H-1)^O.length*(H-3))*(qs.map (fun q => jump q*q-1)).prod ≤
    ((2^43+1)*B*(H+1)^(O.length+1))*(qs.map (fun q => jump q*(q+1))).prod := by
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
  have near' : 2^43*(A:ℚ) ≤ (2^43+1)*(B:ℚ)*∏ q ∈ R,(1+1/(q:ℚ)) := by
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
  change 2^43*(A:ℚ) ≤ (2^43+1)*(B:ℚ)*((num:ℚ)/den*(weight H^O.length*(((H:ℚ)+1)/((H:ℚ)-3)))) at total
  unfold weight at total
  rw [div_pow] at total
  field_simp [ne_of_gt dpos,ne_of_gt h1,ne_of_gt h3] at total
  change 2^43*A*(H-1)^O.length*(H-3)*den ≤ (2^43+1)*B*(H+1)^(O.length+1)*num
  apply (Nat.cast_le (α:=ℚ)).mp
  push_cast [Nat.cast_sub (by omega : 1 ≤ H),Nat.cast_sub (by omega : 3 ≤ H)]
  rw [pow_succ ((H:ℚ)+1)]
  linarith only [total]

private def descending (a b : Entry) : Prop := b.1 ≤ a.1

private instance : DecidableRel descending := fun a b => Nat.decLe b.1 a.1

private instance : Std.Total descending := ⟨fun a b => Nat.le_total b.1 a.1⟩

private instance : IsTrans Entry descending := ⟨fun _ _ _ ab bc => Nat.le_trans bc ab⟩

private def sweep (test : Entry → Bool) (U : ℕ) (xs : List Entry) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ : List Entry => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun e _ recur X Y =>
      let X' := X*(e.2.2.2*e.1-1)
      let Y' := Y*(e.2.2.2*(e.1+1))
      (decide (U ≤ e.1) || decide (Y' < X') || test e) && recur X' Y') xs

private def lowerProd (xs : List Entry) := (xs.map (fun z => z.2.2.2*z.1-1)).prod

private def upperProd (xs : List Entry) := (xs.map (fun z => z.2.2.2*(z.1+1))).prod

private theorem sweep_find {test : Entry → Bool} {U : ℕ} {e : Entry} (hi : e.1 < U) :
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

private theorem sorted_reach {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (e : Entry) (low : 2 ≤ e.1)
    (cs : List Entry) (agree : ∀ z ∈ cs, z.2.2.2=jump z.1) (cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) →
      e.1 ≤ q ∧ ∃ z ∈ cs, z.1=q) :
    ∀ a b, cs.insertionSort descending = a ++ e::b →
      (2^43*A*(H-1)^O.length*(H-3))*lowerProd (e::a) ≤
      ((2^43+1)*B*(H+1)^(O.length+1))*upperProd (e::a) := by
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

private def dynamicAccept (witness : ℕ → ℕ) (p : ℕ) : Bool :=
  !(knownComposite p || properFactor p (witness p))

private theorem prime_accept (wit : ℕ → ℕ) {p : ℕ} (hp : p.Prime) : dynamicAccept wit p = true := by
  simp [dynamicAccept, knownComposite, noFactor hp]

private def dynamicEntries (wit : ℕ → ℕ) (w L H : ℕ) (kept : List ℕ) : List Entry :=
  let ps := (List.range ((H / w).log2)).map (fun j => 2^(j+1)*w-1)
  (ps.filter (fun p => decide (L ≤ p ∧ p < H) && (decide (547 < p) || decide (p ∉ fixed)) && dynamicAccept wit p)).map
    (fun p => ⟨p,w,kept,jump p⟩)

private theorem dynamicEntries_complete (wit : ℕ → ℕ) {w L H p i : ℕ} (kept : List ℕ)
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

private def dynamicCollect (wit : ℕ → ℕ) (L H : ℕ) (O : List ℕ) : Option (List Entry) :=
  gather (fun w kept => some (dynamicEntries wit w L H kept)) H O 1 []

private theorem dynamicCollect_agree {wit : ℕ → ℕ} {L H : ℕ} {O : List ℕ} {xs : List Entry}
    (yes : dynamicCollect wit L H O = some xs) : ∀ e ∈ xs, e.2.2.2 = jump e.1 := by
  apply gather_agree H _ O 1 [] xs yes
  intro w kept ys out
  cases out
  intro e he
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
  rfl

private theorem dynamicCollect_complete {wit : ℕ → ℕ} {O F : List ℕ} {L H p i w : ℕ} {xs : List Entry}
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

private def dynamicOrdered (pool : ℕ → ℕ) (cut : ℕ → ℕ → List ℕ → Bool) (fuel : ℕ) : ℕ → ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → Bool) (fun _ _ _ => false)
    (fun _ recur N t O =>
      if cut N t O then true else
        let A := 9*O.prod
        let B := 2^t
        let U := cutoff A B O.length
        let L := max N (B/(A-B)+1)
        let H := 8*U
        let X := 2^43*A*(H-1)^O.length*(H-3)
        let Y := (2^43+1)*B*(H+1)^(O.length+1)
        decide (B*(2^43+1) < A*2^43) && (decide (U ≤ L) ||
          match dynamicCollect pool L H O with
          | none => false
          | some cs => sweep (fun e => recur (e.1+1) (t+((e.1+1)/e.2.1).log2) (e.1::e.2.2.1))
            U (cs.insertionSort descending) X Y)) fuel

private theorem dynamicOrdered_zero (pool : ℕ → ℕ) (cut : ℕ → ℕ → List ℕ → Bool) (N t : ℕ) (O : List ℕ) :
    dynamicOrdered pool cut 0 N t O = false := rfl

private theorem dynamicOrdered_step (pool : ℕ → ℕ) (cut : ℕ → ℕ → List ℕ → Bool) (k N t : ℕ) (O : List ℕ) :
    dynamicOrdered pool cut (k+1) N t O =
    if cut N t O then true else
      let A := 9*O.prod
      let B := 2^t
      let U := cutoff A B O.length
      let L := max N (B/(A-B)+1)
      let H := 8*U
      let X := 2^43*A*(H-1)^O.length*(H-3)
      let Y := (2^43+1)*B*(H+1)^(O.length+1)
      decide (B*(2^43+1) < A*2^43) && (decide (U ≤ L) ||
        match dynamicCollect pool L H O with
        | none => false
        | some cs => sweep (fun e => dynamicOrdered pool cut k (e.1+1) (t+((e.1+1)/e.2.1).log2) (e.1::e.2.2.1))
          U (cs.insertionSort descending) X Y) := rfl

private theorem dynamicOrdered_sound (pool : ℕ → ℕ)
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
      let A := 9*O.prod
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
            U (cs.insertionSort descending) (2^43*A*(H-1)^O.length*(H-3)) ((2^43+1)*B*(H+1)^(O.length+1))) = true at pass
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

private def witness (_ : ℕ) : ℕ := 1
private def marked (xs : List (ℕ × ℕ × List ℕ)) (N t : ℕ) (O : List ℕ) : Bool :=
  xs.any (fun x => x.1 == N && x.2.1 == t && x.2.2 == O)

private theorem marked_sound (xs : List (ℕ × ℕ × List ℕ))
    (hs : ∀ x ∈ xs, Dead x.1 x.2.1 x.2.2) (N t : ℕ) (O : List ℕ) :
    marked xs N t O = true → Dead N t O := by
  intro yes
  obtain ⟨x,hx,eq⟩ := List.any_eq_true.mp yes
  simp only [Bool.and_eq_true,beq_iff_eq] at eq
  rcases eq with ⟨⟨hn,ht⟩,ho⟩
  simpa only [←hn,←ht,←ho] using hs x hx


private theorem advance (s : ℕ × ℕ × List ℕ) (xs : List (ℕ × ℕ × List ℕ))
    (closed : ∀ r ∈ xs, Dead r.1 r.2.1 r.2.2) (fuel : ℕ) :
    dynamicOrdered witness (marked xs) fuel s.1 s.2.1 s.2.2 = true → Dead s.1 s.2.1 s.2.2 :=
  dynamicOrdered_sound witness (marked xs) (marked_sound xs closed) fuel s.1 s.2.1 s.2.2

private theorem noMarkedStates {P : (ℕ × ℕ × List ℕ) → Prop} : ∀ x ∈ ([] : List (ℕ × ℕ × List ℕ)), P x := by simp

private theorem consMarkedStates {P : (ℕ × ℕ × List ℕ) → Prop} {s : ℕ × ℕ × List ℕ} {xs : List (ℕ × ℕ × List ℕ)}
    (hs : P s) (hr : ∀ r ∈ xs, P r) : ∀ r ∈ s::xs, P r := by
  intro r h
  rcases List.mem_cons.mp h with rfl | h
  · exact hs
  · exact hr r h

set_option maxRecDepth 8192 in
private theorem cert0 : Dead 131072 74 [131071, 3061, 823, 11, 127, 487, 9343] :=
  advance (131072, 74, [131071, 3061, 823, 11, 127, 487, 9343]) [] noMarkedStates 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert1 : Dead 1685504 93 [1685503, 8191, 487, 127, 73, 11, 3061, 524287] :=
  advance (1685504, 93, [1685503, 8191, 487, 127, 73, 11, 3061, 524287]) [] noMarkedStates 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert2 : Dead 8192 63 [8191, 487, 127, 73, 11, 823, 3061] :=
  advance (8192, 63, [8191, 487, 127, 73, 11, 823, 3061]) [(1685504, 93, [1685503, 8191, 487, 127, 73, 11, 3061, 524287])] (consMarkedStates cert1 noMarkedStates) 6 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert3 : Dead 1532 49 [1531, 487, 127, 73, 11, 823] :=
  advance (1532, 49, [1531, 487, 127, 73, 11, 823]) [(131072, 74, [131071, 3061, 823, 11, 127, 487, 9343]), (8192, 63, [8191, 487, 127, 73, 11, 823, 3061])] (consMarkedStates cert0 (consMarkedStates cert2 noMarkedStates)) 6 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert4 : Dead 1048448 82 [1048447, 18541, 1051, 103, 487, 524287] :=
  advance (1048448, 82, [1048447, 18541, 1051, 103, 487, 524287]) [] noMarkedStates 9 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert5 : Dead 18542 56 [18541, 1051, 103, 487, 8191] :=
  advance (18542, 56, [18541, 1051, 103, 487, 8191]) [(1048448, 82, [1048447, 18541, 1051, 103, 487, 524287])] (consMarkedStates cert4 noMarkedStates) 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert6 : Dead 8192 55 [8191, 487, 127, 73, 103, 1051] :=
  advance (8192, 55, [8191, 487, 127, 73, 103, 1051]) [(18542, 56, [18541, 1051, 103, 487, 8191])] (consMarkedStates cert5 noMarkedStates) 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert7 : Dead 1052 42 [1051, 103, 73, 127, 487] :=
  advance (1052, 42, [1051, 103, 73, 127, 487]) [(8192, 55, [8191, 487, 127, 73, 103, 1051])] (consMarkedStates cert6 noMarkedStates) 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert8 : Dead 131072 82 [131071, 9343, 4201, 823, 8191, 15493] :=
  advance (131072, 82, [131071, 9343, 4201, 823, 8191, 15493]) [] noMarkedStates 10 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert9 : Dead 9344 64 [9343, 4201, 61, 127, 823, 8191] :=
  advance (9344, 64, [9343, 4201, 61, 127, 823, 8191]) [(131072, 82, [131071, 9343, 4201, 823, 8191, 15493])] (consMarkedStates cert8 noMarkedStates) 10 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert10 : Dead 144848 69 [144847, 1951, 191, 73, 127, 131071] :=
  advance (144848, 69, [144847, 1951, 191, 73, 127, 131071]) [] noMarkedStates 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert11 : Dead 33554168 109 [33554167, 1048573, 249727, 120157, 127, 537853] :=
  advance (33554168, 109, [33554167, 1048573, 249727, 120157, 127, 537853]) [] noMarkedStates 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert12 : Dead 85844 50 [85843, 823, 127, 73, 191] :=
  advance (85844, 50, [85843, 823, 127, 73, 191]) [] noMarkedStates 9 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert13 : Dead 524288 94 [524287, 131071, 1951, 823, 74167, 268927] :=
  advance (524288, 94, [524287, 131071, 1951, 823, 74167, 268927]) [] noMarkedStates 10 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert14 : Dead 85844 53 [85843, 191, 823, 74167] :=
  advance (85844, 53, [85843, 191, 823, 74167]) [] noMarkedStates 11 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert15 : Dead 74168 51 [74167, 823, 11, 191, 1951] :=
  advance (74168, 51, [74167, 823, 11, 191, 1951]) [(524288, 94, [524287, 131071, 1951, 823, 74167, 268927]), (85844, 53, [85843, 191, 823, 74167])] (consMarkedStates cert13 (consMarkedStates cert14 noMarkedStates)) 9 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert16 : Dead 33554168 113 [33554167, 3995647, 1048573, 823, 127, 73, 1075693] :=
  advance (33554168, 113, [33554167, 3995647, 1048573, 823, 127, 73, 1075693]) [] noMarkedStates 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert17 : Dead 1048574 93 [1048573, 823, 127, 73, 1951, 131071, 537847] :=
  advance (1048574, 93, [1048573, 823, 127, 73, 1951, 131071, 537847]) [(33554168, 113, [33554167, 3995647, 1048573, 823, 127, 73, 1075693])] (consMarkedStates cert16 noMarkedStates) 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert18 : Dead 249728 77 [249727, 67231, 823, 127, 73, 131071] :=
  advance (249728, 77, [249727, 67231, 823, 127, 73, 131071]) [] noMarkedStates 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert19 : Dead 67232 53 [67231, 823, 127, 73, 1951] :=
  advance (67232, 53, [67231, 823, 127, 73, 1951]) [(1048574, 93, [1048573, 823, 127, 73, 1951, 131071, 537847]), (249728, 77, [249727, 67231, 823, 127, 73, 131071])] (consMarkedStates cert17 (consMarkedStates cert18 noMarkedStates)) 9 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert20 : Dead 1952 48 [1951, 191, 11, 73, 127, 823] :=
  advance (1952, 48, [1951, 191, 11, 73, 127, 823]) [(144848, 69, [144847, 1951, 191, 73, 127, 131071]), (33554168, 109, [33554167, 1048573, 249727, 120157, 127, 537853]), (85844, 50, [85843, 823, 127, 73, 191]), (74168, 51, [74167, 823, 11, 191, 1951]), (67232, 53, [67231, 823, 127, 73, 1951])] (consMarkedStates cert10 (consMarkedStates cert11 (consMarkedStates cert12 (consMarkedStates cert15 (consMarkedStates cert19 noMarkedStates))))) 11 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert21 : Dead 824 43 [823, 127, 73, 11, 61, 191] :=
  advance (824, 43, [823, 127, 73, 11, 61, 191]) [(9344, 64, [9343, 4201, 61, 127, 823, 8191]), (1952, 48, [1951, 191, 11, 73, 127, 823])] (consMarkedStates cert9 (consMarkedStates cert20 noMarkedStates)) 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert22 : Dead 128 34 [127, 73, 3, 11, 61, 103] :=
  advance (128, 34, [127, 73, 3, 11, 61, 103]) [(1532, 49, [1531, 487, 127, 73, 11, 823]), (1052, 42, [1051, 103, 73, 127, 487]), (824, 43, [823, 127, 73, 11, 61, 191])] (consMarkedStates cert3 (consMarkedStates cert7 (consMarkedStates cert21 noMarkedStates))) 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert23 : Dead 62 23 [61, 37, 13, 11, 3] :=
  advance (62, 23, [61, 37, 13, 11, 3]) [(128, 34, [127, 73, 3, 11, 61, 103])] (consMarkedStates cert22 noMarkedStates) 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert24 : Dead 1048574 90 [1048573, 131071, 8263, 991, 73, 127, 13183] :=
  advance (1048574, 90, [1048573, 131071, 8263, 991, 73, 127, 13183]) [] noMarkedStates 5 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert25 : Dead 13184 53 [13183, 127, 73, 991, 8263] :=
  advance (13184, 53, [13183, 127, 73, 991, 8263]) [(1048574, 90, [1048573, 131071, 8263, 991, 73, 127, 13183])] (consMarkedStates cert24 noMarkedStates) 9 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert26 : Dead 8264 46 [8263, 991, 103, 73, 127] :=
  advance (8264, 46, [8263, 991, 103, 73, 127]) [(13184, 53, [13183, 127, 73, 991, 8263])] (consMarkedStates cert25 noMarkedStates) 12 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert27 : Dead 524288 93 [524287, 13183, 1033, 127, 991, 8191, 149503] :=
  advance (524288, 93, [524287, 13183, 1033, 127, 991, 8191, 149503]) [] noMarkedStates 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert28 : Dead 4198112 115 [4198111, 524287, 13183, 73, 8191, 131071, 2029567] :=
  advance (4198112, 115, [4198111, 524287, 13183, 73, 8191, 131071, 2029567]) [] noMarkedStates 9 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert29 : Dead 16777184 120 [16777183, 2029567, 8191, 73, 127, 1033, 13183, 4194271] :=
  advance (16777184, 120, [16777183, 2029567, 8191, 73, 127, 1033, 13183, 4194271]) [] noMarkedStates 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert30 : Dead 4194272 115 [4194271, 524287, 13183, 1033, 127, 73, 8191, 2029567] :=
  advance (4194272, 115, [4194271, 524287, 13183, 1033, 127, 73, 8191, 2029567]) [(16777184, 120, [16777183, 2029567, 8191, 73, 127, 1033, 13183, 4194271])] (consMarkedStates cert29 noMarkedStates) 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert31 : Dead 524288 99 [524287, 13183, 1033, 127, 73, 991, 8191, 131071] :=
  advance (524288, 99, [524287, 13183, 1033, 127, 73, 991, 8191, 131071]) [(4198112, 115, [4198111, 524287, 13183, 73, 8191, 131071, 2029567]), (4194272, 115, [4194271, 524287, 13183, 1033, 127, 73, 8191, 2029567])] (consMarkedStates cert28 (consMarkedStates cert30 noMarkedStates)) 11 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert32 : Dead 131072 80 [131071, 8191, 991, 73, 127, 1033, 13183] :=
  advance (131072, 80, [131071, 8191, 991, 73, 127, 1033, 13183]) [(524288, 99, [524287, 13183, 1033, 127, 73, 991, 8191, 131071])] (consMarkedStates cert31 noMarkedStates) 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert33 : Dead 8192 56 [8191, 991, 103, 73, 127, 1033] :=
  advance (8192, 56, [8191, 991, 103, 73, 127, 1033]) [(524288, 93, [524287, 13183, 1033, 127, 991, 8191, 149503]), (131072, 80, [131071, 8191, 991, 73, 127, 1033, 13183])] (consMarkedStates cert27 (consMarkedStates cert32 noMarkedStates)) 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert34 : Dead 524288 60 [524287, 823, 31, 73, 127, 1033] :=
  advance (524288, 60, [524287, 823, 31, 73, 127, 1033]) [] noMarkedStates 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert35 : Dead 52322 74 [52321, 9343, 7933, 11, 6007, 8191] :=
  advance (52322, 74, [52321, 9343, 7933, 11, 6007, 8191]) [] noMarkedStates 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert36 : Dead 16777184 102 [16777183, 6007, 103, 127, 9343, 63463, 720763] :=
  advance (16777184, 102, [16777183, 6007, 103, 127, 9343, 63463, 720763]) [] noMarkedStates 6 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert37 : Dead 524288 95 [524287, 16381, 6007, 103, 11, 127, 9343, 63463] :=
  advance (524288, 95, [524287, 16381, 6007, 103, 11, 127, 9343, 63463]) [(16777184, 102, [16777183, 6007, 103, 127, 9343, 63463, 720763])] (consMarkedStates cert36 noMarkedStates) 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert38 : Dead 16382 73 [16381, 6007, 103, 11, 127, 7933, 9343] :=
  advance (16382, 73, [16381, 6007, 103, 11, 127, 7933, 9343]) [(524288, 95, [524287, 16381, 6007, 103, 11, 127, 9343, 63463])] (consMarkedStates cert37 noMarkedStates) 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert39 : Dead 2096894 107 [2096893, 13183, 6007, 11, 127, 7933, 9343, 1048573] :=
  advance (2096894, 107, [2096893, 13183, 6007, 11, 127, 7933, 9343, 1048573]) [] noMarkedStates 6 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert40 : Dead 1048448 105 [1048447, 13183, 6007, 11, 127, 7933, 9343, 524287] :=
  advance (1048448, 105, [1048447, 13183, 6007, 11, 127, 7933, 9343, 524287]) [(2096894, 107, [2096893, 13183, 6007, 11, 127, 7933, 9343, 1048573])] (consMarkedStates cert39 noMarkedStates) 6 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert41 : Dead 1015424 105 [1015423, 13183, 8191, 6007, 11, 127, 9343, 524287] :=
  advance (1015424, 105, [1015423, 13183, 8191, 6007, 11, 127, 9343, 524287]) [] noMarkedStates 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert42 : Dead 13184 79 [13183, 8191, 6007, 11, 127, 7933, 9343] :=
  advance (13184, 79, [13183, 8191, 6007, 11, 127, 7933, 9343]) [(1048448, 105, [1048447, 13183, 6007, 11, 127, 7933, 9343, 524287]), (1015424, 105, [1015423, 13183, 8191, 6007, 11, 127, 9343, 524287])] (consMarkedStates cert40 (consMarkedStates cert41 noMarkedStates)) 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert43 : Dead 8192 65 [8191, 6007, 103, 11, 73, 127, 7933] :=
  advance (8192, 65, [8191, 6007, 103, 11, 73, 127, 7933]) [(52322, 74, [52321, 9343, 7933, 11, 6007, 8191]), (16382, 73, [16381, 6007, 103, 11, 127, 7933, 9343]), (13184, 79, [13183, 8191, 6007, 11, 127, 7933, 9343])] (consMarkedStates cert35 (consMarkedStates cert38 (consMarkedStates cert42 noMarkedStates))) 9 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert44 : Dead 6008 51 [6007, 103, 11, 73, 127, 3967] :=
  advance (6008, 51, [6007, 103, 11, 73, 127, 3967]) [(8192, 65, [8191, 6007, 103, 11, 73, 127, 7933])] (consMarkedStates cert43 noMarkedStates) 6 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert45 : Dead 752 41 [751, 103, 31, 11, 73, 127] :=
  advance (752, 41, [751, 103, 31, 11, 73, 127]) [(6008, 51, [6007, 103, 11, 73, 127, 3967])] (consMarkedStates cert44 noMarkedStates) 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert46 : Dead 128 37 [127, 73, 11, 31, 47, 103] :=
  advance (128, 37, [127, 73, 11, 31, 47, 103]) [(8264, 46, [8263, 991, 103, 73, 127]), (8192, 56, [8191, 991, 103, 73, 127, 1033]), (524288, 60, [524287, 823, 31, 73, 127, 1033]), (752, 41, [751, 103, 31, 11, 73, 127])] (consMarkedStates cert26 (consMarkedStates cert33 (consMarkedStates cert34 (consMarkedStates cert45 noMarkedStates)))) 9 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert47 : Dead 9134 38 [9133, 751, 73, 61] :=
  advance (9134, 38, [9133, 751, 73, 61]) [] noMarkedStates 11 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert48 : Dead 8192 50 [8191, 751, 73, 61, 4567] :=
  advance (8192, 50, [8191, 751, 73, 61, 4567]) [] noMarkedStates 6 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert49 : Dead 752 34 [751, 73, 61, 571] :=
  advance (752, 34, [751, 73, 61, 571]) [(9134, 38, [9133, 751, 73, 61]), (8192, 50, [8191, 751, 73, 61, 4567])] (consMarkedStates cert47 (consMarkedStates cert48 noMarkedStates)) 11 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert50 : Dead 131072 79 [131071, 66103, 9343, 8191, 101293] :=
  advance (131072, 79, [131071, 66103, 9343, 8191, 101293]) [] noMarkedStates 12 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert51 : Dead 8264 48 [8263, 73, 13, 487, 8191] :=
  advance (8264, 48, [8263, 73, 13, 487, 8191]) [(131072, 79, [131071, 66103, 9343, 8191, 101293])] (consMarkedStates cert50 noMarkedStates) 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert52 : Dead 60728 54 [60727, 8191, 487, 8263] :=
  advance (60728, 54, [60727, 8191, 487, 8263]) [] noMarkedStates 6 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert53 : Dead 8192 48 [8191, 1033, 487, 7591] :=
  advance (8192, 48, [8191, 1033, 487, 7591]) [(60728, 54, [60727, 8191, 487, 8263])] (consMarkedStates cert52 noMarkedStates) 9 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert54 : Dead 524288 86 [524287, 131071, 11, 751, 101293, 149503] :=
  advance (524288, 86, [524287, 131071, 11, 751, 101293, 149503]) [] noMarkedStates 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert55 : Dead 752 35 [751, 73, 13, 11, 487] :=
  advance (752, 35, [751, 73, 13, 11, 487]) [(524288, 86, [524287, 131071, 11, 751, 101293, 149503])] (consMarkedStates cert54 noMarkedStates) 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert56 : Dead 74 28 [73, 47, 13, 11, 61] :=
  advance (74, 28, [73, 47, 13, 11, 61]) [(752, 34, [751, 73, 61, 571]), (8264, 48, [8263, 73, 13, 487, 8191]), (8192, 48, [8191, 1033, 487, 7591]), (752, 35, [751, 73, 13, 11, 487])] (consMarkedStates cert49 (consMarkedStates cert51 (consMarkedStates cert53 (consMarkedStates cert55 noMarkedStates)))) 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert57 : Dead 48 26 [47, 37, 31, 13, 11] :=
  advance (48, 26, [47, 37, 31, 13, 11]) [(128, 37, [127, 73, 11, 31, 47, 103]), (74, 28, [73, 47, 13, 11, 61])] (consMarkedStates cert46 (consMarkedStates cert56 noMarkedStates)) 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert58 : Dead 47 22 [3, 11, 13, 31, 37] :=
  advance (47, 22, [3, 11, 13, 31, 37]) [(62, 23, [61, 37, 13, 11, 3]), (48, 26, [47, 37, 31, 13, 11])] (consMarkedStates cert23 (consMarkedStates cert57 noMarkedStates)) 6 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert59 : Dead 62 24 [61, 43, 19, 13, 3] :=
  advance (62, 24, [61, 43, 19, 13, 3]) [] noMarkedStates 6 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert60 : Dead 249728 88 [249727, 131071, 43, 19, 823, 8191, 190753] :=
  advance (249728, 88, [249727, 131071, 43, 19, 823, 8191, 190753]) [] noMarkedStates 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert61 : Dead 190754 81 [190753, 8191, 823, 19, 43, 1951, 131071] :=
  advance (190754, 81, [190753, 8191, 823, 19, 43, 1951, 131071]) [(249728, 88, [249727, 131071, 43, 19, 823, 8191, 190753])] (consMarkedStates cert60 noMarkedStates) 14 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert62 : Dead 131072 80 [131071, 1951, 751, 43, 19, 127, 823, 8191] :=
  advance (131072, 80, [131071, 1951, 751, 43, 19, 127, 823, 8191]) [(190754, 81, [190753, 8191, 823, 19, 43, 1951, 131071])] (consMarkedStates cert61 noMarkedStates) 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert63 : Dead 1952 50 [1951, 751, 43, 19, 127, 823] :=
  advance (1952, 50, [1951, 751, 43, 19, 127, 823]) [(131072, 80, [131071, 1951, 751, 43, 19, 127, 823, 8191])] (consMarkedStates cert62 noMarkedStates) 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert64 : Dead 26162 64 [26161, 1213, 43, 47, 1951, 16381] :=
  advance (26162, 64, [26161, 1213, 43, 47, 1951, 16381]) [] noMarkedStates 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert65 : Dead 15608 65 [15607, 103, 47, 43, 127, 1213, 8191] :=
  advance (15608, 65, [15607, 103, 47, 43, 127, 1213, 8191]) [] noMarkedStates 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert66 : Dead 131072 86 [131071, 8191, 1213, 127, 43, 47, 1951, 13183] :=
  advance (131072, 86, [131071, 8191, 1213, 127, 43, 47, 1951, 13183]) [] noMarkedStates 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert67 : Dead 1952 49 [1951, 103, 47, 43, 127, 1213] :=
  advance (1952, 49, [1951, 103, 47, 43, 127, 1213]) [(26162, 64, [26161, 1213, 43, 47, 1951, 16381]), (15608, 65, [15607, 103, 47, 43, 127, 1213, 8191]), (131072, 86, [131071, 8191, 1213, 127, 43, 47, 1951, 13183])] (consMarkedStates cert64 (consMarkedStates cert65 (consMarkedStates cert66 noMarkedStates))) 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert68 : Dead 8192 59 [8191, 607, 47, 43, 61, 127, 823] :=
  advance (8192, 59, [8191, 607, 47, 43, 61, 127, 823]) [] noMarkedStates 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert69 : Dead 154724 77 [154723, 8191, 127, 607, 5503, 31231] :=
  advance (154724, 77, [154723, 8191, 127, 607, 5503, 31231]) [] noMarkedStates 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert70 : Dead 33554168 143 [33554167, 1397761, 31231, 607, 47, 1048447, 1685503, 16777183] :=
  advance (33554168, 143, [33554167, 1397761, 31231, 607, 47, 1048447, 1685503, 16777183]) [] noMarkedStates 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert71 : Dead 1397762 119 [1397761, 524287, 31231, 607, 47, 823, 131071, 1048447] :=
  advance (1397762, 119, [1397761, 524287, 31231, 607, 47, 823, 131071, 1048447]) [(33554168, 143, [33554167, 1397761, 31231, 607, 47, 1048447, 1685503, 16777183])] (consMarkedStates cert70 noMarkedStates) 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert72 : Dead 770048 125 [770047, 131071, 8191, 823, 127, 607, 5503, 31231, 524287] :=
  advance (770048, 125, [770047, 131071, 8191, 823, 127, 607, 5503, 31231, 524287]) [] noMarkedStates 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert73 : Dead 524288 111 [524287, 31231, 5503, 607, 47, 127, 823, 8191, 131071] :=
  advance (524288, 111, [524287, 31231, 5503, 607, 47, 127, 823, 8191, 131071]) [(1397762, 119, [1397761, 524287, 31231, 607, 47, 823, 131071, 1048447]), (770048, 125, [770047, 131071, 8191, 823, 127, 607, 5503, 31231, 524287])] (consMarkedStates cert71 (consMarkedStates cert72 noMarkedStates)) 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert74 : Dead 31232 75 [31231, 5503, 607, 47, 127, 823, 8191] :=
  advance (31232, 75, [31231, 5503, 607, 47, 127, 823, 8191]) [(154724, 77, [154723, 8191, 127, 607, 5503, 31231]), (524288, 111, [524287, 31231, 5503, 607, 47, 127, 823, 8191, 131071])] (consMarkedStates cert69 (consMarkedStates cert73 noMarkedStates)) 9 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert75 : Dead 131072 88 [131071, 31231, 8191, 607, 43, 751, 52321] :=
  advance (131072, 88, [131071, 31231, 8191, 607, 43, 751, 52321]) [] noMarkedStates 14 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert76 : Dead 26162 61 [26161, 751, 61, 43, 607, 8191] :=
  advance (26162, 61, [26161, 751, 61, 43, 607, 8191]) [(131072, 88, [131071, 31231, 8191, 607, 43, 751, 52321])] (consMarkedStates cert75 noMarkedStates) 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert77 : Dead 26162 64 [26161, 8191, 607, 751, 20983] :=
  advance (26162, 64, [26161, 8191, 607, 751, 20983]) [] noMarkedStates 11 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert78 : Dead 524288 129 [524287, 210943, 131071, 751, 127, 43, 31231, 155383, 262111] :=
  advance (524288, 129, [524287, 210943, 131071, 751, 127, 43, 31231, 155383, 262111]) [] noMarkedStates 10 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert79 : Dead 190754 95 [190753, 131071, 43, 103, 8191, 31231, 155383] :=
  advance (190754, 95, [190753, 131071, 43, 103, 8191, 31231, 155383]) [] noMarkedStates 9 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert80 : Dead 155384 94 [155383, 31231, 8191, 103, 43, 127, 751, 131071] :=
  advance (155384, 94, [155383, 31231, 8191, 103, 43, 127, 751, 131071]) [(524288, 129, [524287, 210943, 131071, 751, 127, 43, 31231, 155383, 262111]), (190754, 95, [190753, 131071, 43, 103, 8191, 31231, 155383])] (consMarkedStates cert78 (consMarkedStates cert79 noMarkedStates)) 10 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert81 : Dead 31232 74 [31231, 8191, 103, 43, 127, 751, 19423] :=
  advance (31232, 74, [31231, 8191, 103, 43, 127, 751, 19423]) [(155384, 94, [155383, 31231, 8191, 103, 43, 127, 751, 131071])] (consMarkedStates cert80 noMarkedStates) 10 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert82 : Dead 2096894 126 [2096893, 524287, 155383, 26161, 43, 751, 131071, 499711] :=
  advance (2096894, 126, [2096893, 524287, 155383, 26161, 43, 751, 131071, 499711]) [] noMarkedStates 10 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert83 : Dead 524288 110 [524287, 155383, 26161, 43, 61, 751, 131071, 262111] :=
  advance (524288, 110, [524287, 155383, 26161, 43, 61, 751, 131071, 262111]) [] noMarkedStates 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert84 : Dead 155384 86 [155383, 26161, 8191, 43, 61, 751, 131071] :=
  advance (155384, 86, [155383, 26161, 8191, 43, 61, 751, 131071]) [(2096894, 126, [2096893, 524287, 155383, 26161, 43, 751, 131071, 499711]), (524288, 110, [524287, 155383, 26161, 43, 61, 751, 131071, 262111])] (consMarkedStates cert82 (consMarkedStates cert83 noMarkedStates)) 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert85 : Dead 91622 67 [91621, 19423, 43, 8191, 26161] :=
  advance (91622, 67, [91621, 19423, 43, 8191, 26161]) [] noMarkedStates 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert86 : Dead 52322 67 [52321, 19423, 751, 61, 43, 8191] :=
  advance (52322, 67, [52321, 19423, 751, 61, 43, 8191]) [] noMarkedStates 11 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert87 : Dead 26162 66 [26161, 8191, 43, 61, 751, 19423] :=
  advance (26162, 66, [26161, 8191, 43, 61, 751, 19423]) [(155384, 86, [155383, 26161, 8191, 43, 61, 751, 131071]), (91622, 67, [91621, 19423, 43, 8191, 26161]), (52322, 67, [52321, 19423, 751, 61, 43, 8191])] (consMarkedStates cert84 (consMarkedStates cert85 (consMarkedStates cert86 noMarkedStates))) 10 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert88 : Dead 20984 68 [20983, 8191, 103, 127, 751, 19423] :=
  advance (20984, 68, [20983, 8191, 103, 127, 751, 19423]) [] noMarkedStates 10 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert89 : Dead 131072 87 [131071, 16381, 751, 127, 43, 103, 607, 31231] :=
  advance (131072, 87, [131071, 16381, 751, 127, 43, 103, 607, 31231]) [] noMarkedStates 9 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert90 : Dead 6152192 111 [6152191, 131071, 16381, 61, 43, 607, 26161, 524287] :=
  advance (6152192, 111, [6152191, 131071, 16381, 61, 43, 607, 26161, 524287]) [] noMarkedStates 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert91 : Dead 7995392 120 [7995391, 524287, 26161, 607, 43, 751, 16381, 4194271] :=
  advance (7995392, 120, [7995391, 524287, 26161, 607, 43, 751, 16381, 4194271]) [] noMarkedStates 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert92 : Dead 16777184 139 [16777183, 13363711, 4194271, 16381, 61, 6152191, 13394431] :=
  advance (16777184, 139, [16777183, 13363711, 4194271, 16381, 61, 6152191, 13394431]) [] noMarkedStates 6 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert93 : Dead 16777184 124 [16777183, 6152191, 607, 61, 16381, 4194271, 8999383] :=
  advance (16777184, 124, [16777183, 6152191, 607, 61, 16381, 4194271, 8999383]) [] noMarkedStates 9 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert94 : Dead 33554168 150 [33554167, 13394431, 6152191, 607, 43, 16381, 7995391, 16777183] :=
  advance (33554168, 150, [33554167, 13394431, 6152191, 607, 43, 16381, 7995391, 16777183]) [] noMarkedStates 9 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert95 : Dead 13394432 142 [13394431, 6152191, 524287, 607, 43, 16381, 4194271, 7995391] :=
  advance (13394432, 142, [13394431, 6152191, 524287, 607, 43, 16381, 4194271, 7995391]) [(33554168, 150, [33554167, 13394431, 6152191, 607, 43, 16381, 7995391, 16777183])] (consMarkedStates cert94 noMarkedStates) 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert96 : Dead 13363712 142 [13363711, 6152191, 524287, 26161, 16381, 4194271, 7995391] :=
  advance (13363712, 142, [13363711, 6152191, 524287, 26161, 16381, 4194271, 7995391]) [] noMarkedStates 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert97 : Dead 255852512 148 [255852511, 8999383, 524287, 607, 16381, 33554167, 98435053] :=
  advance (255852512, 148, [255852511, 8999383, 524287, 607, 16381, 33554167, 98435053]) [] noMarkedStates 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert98 : Dead 255852512 155 [255852511, 33548287, 607, 524287, 6152191, 8999383, 33554167] :=
  advance (255852512, 155, [255852511, 33548287, 607, 524287, 6152191, 8999383, 33554167]) [] noMarkedStates 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert99 : Dead 33548288 147 [33548287, 7995391, 4194271, 607, 524287, 6152191, 8999383] :=
  advance (33548288, 147, [33548287, 7995391, 4194271, 607, 524287, 6152191, 8999383]) [(255852512, 155, [255852511, 33548287, 607, 524287, 6152191, 8999383, 33554167])] (consMarkedStates cert98 noMarkedStates) 9 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert100 : Dead 8999384 136 [8999383, 6152191, 524287, 607, 16381, 4194271, 7995391] :=
  advance (8999384, 136, [8999383, 6152191, 524287, 607, 16381, 4194271, 7995391]) [(255852512, 148, [255852511, 8999383, 524287, 607, 16381, 33554167, 98435053]), (33548288, 147, [33548287, 7995391, 4194271, 607, 524287, 6152191, 8999383])] (consMarkedStates cert97 (consMarkedStates cert99 noMarkedStates)) 10 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert101 : Dead 7995392 133 [7995391, 4194271, 16381, 43, 607, 26161, 524287, 6152191] :=
  advance (7995392, 133, [7995391, 4194271, 16381, 43, 607, 26161, 524287, 6152191]) [(13394432, 142, [13394431, 6152191, 524287, 607, 43, 16381, 4194271, 7995391]), (13363712, 142, [13363711, 6152191, 524287, 26161, 16381, 4194271, 7995391]), (8999384, 136, [8999383, 6152191, 524287, 607, 16381, 4194271, 7995391])] (consMarkedStates cert95 (consMarkedStates cert96 (consMarkedStates cert100 noMarkedStates))) 11 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert102 : Dead 6152192 116 [6152191, 524287, 26161, 607, 43, 61, 16381, 4194271] :=
  advance (6152192, 116, [6152191, 524287, 26161, 607, 43, 61, 16381, 4194271]) [(16777184, 139, [16777183, 13363711, 4194271, 16381, 61, 6152191, 13394431]), (16777184, 124, [16777183, 6152191, 607, 61, 16381, 4194271, 8999383]), (7995392, 133, [7995391, 4194271, 16381, 43, 607, 26161, 524287, 6152191])] (consMarkedStates cert92 (consMarkedStates cert93 (consMarkedStates cert101 noMarkedStates))) 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert103 : Dead 4194272 103 [4194271, 16381, 751, 61, 43, 607, 26161, 524287] :=
  advance (4194272, 103, [4194271, 16381, 751, 61, 43, 607, 26161, 524287]) [(7995392, 120, [7995391, 524287, 26161, 607, 43, 751, 16381, 4194271]), (6152192, 116, [6152191, 524287, 26161, 607, 43, 61, 16381, 4194271])] (consMarkedStates cert91 (consMarkedStates cert102 noMarkedStates)) 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert104 : Dead 7995392 135 [7995391, 3340927, 131071, 16381, 26161, 524287, 6152191] :=
  advance (7995392, 135, [7995391, 3340927, 131071, 16381, 26161, 524287, 6152191]) [] noMarkedStates 10 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert105 : Dead 13394432 119 [13394431, 3340927, 16381, 751, 61, 524287, 4194271] :=
  advance (13394432, 119, [13394431, 3340927, 16381, 751, 61, 524287, 4194271]) [] noMarkedStates 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert106 : Dead 3340928 105 [3340927, 131071, 16381, 751, 61, 26161, 524287] :=
  advance (3340928, 105, [3340927, 131071, 16381, 751, 61, 26161, 524287]) [(7995392, 135, [7995391, 3340927, 131071, 16381, 26161, 524287, 6152191]), (13394432, 119, [13394431, 3340927, 16381, 751, 61, 524287, 4194271])] (consMarkedStates cert104 (consMarkedStates cert105 noMarkedStates)) 11 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert107 : Dead 13394432 128 [13394431, 6152191, 499711, 16381, 4194271, 13363711] :=
  advance (13394432, 128, [13394431, 6152191, 499711, 16381, 4194271, 13363711]) [] noMarkedStates 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert108 : Dead 8999384 113 [8999383, 4194271, 16381, 607, 499711, 6152191] :=
  advance (8999384, 113, [8999383, 4194271, 16381, 607, 499711, 6152191]) [] noMarkedStates 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert109 : Dead 6152192 110 [6152191, 499711, 26161, 607, 43, 16381, 4194271] :=
  advance (6152192, 110, [6152191, 499711, 26161, 607, 43, 16381, 4194271]) [(13394432, 128, [13394431, 6152191, 499711, 16381, 4194271, 13363711]), (8999384, 113, [8999383, 4194271, 16381, 607, 499711, 6152191])] (consMarkedStates cert107 (consMarkedStates cert108 noMarkedStates)) 13 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert110 : Dead 3340928 99 [3340927, 131071, 16381, 751, 26161, 499711] :=
  advance (3340928, 99, [3340927, 131071, 16381, 751, 26161, 499711]) [] noMarkedStates 9 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert111 : Dead 26162 62 [26161, 607, 43, 61, 751, 16381] :=
  advance (26162, 62, [26161, 607, 43, 61, 751, 16381]) [(6152192, 111, [6152191, 131071, 16381, 61, 43, 607, 26161, 524287]), (4194272, 103, [4194271, 16381, 751, 61, 43, 607, 26161, 524287]), (3340928, 105, [3340927, 131071, 16381, 751, 61, 26161, 524287]), (6152192, 110, [6152191, 499711, 26161, 607, 43, 16381, 4194271]), (3340928, 99, [3340927, 131071, 16381, 751, 26161, 499711])] (consMarkedStates cert90 (consMarkedStates cert103 (consMarkedStates cert106 (consMarkedStates cert109 (consMarkedStates cert110 noMarkedStates))))) 6 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert112 : Dead 16382 61 [16381, 751, 127, 61, 43, 103, 607] :=
  advance (16382, 61, [16381, 751, 127, 61, 43, 103, 607]) [(131072, 87, [131071, 16381, 751, 127, 43, 103, 607, 31231]), (26162, 62, [26161, 607, 43, 61, 751, 16381])] (consMarkedStates cert89 (consMarkedStates cert111 noMarkedStates)) 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert113 : Dead 13393928 147 [13393927, 4194271, 1048573, 52201, 499711, 2096893, 6152191] :=
  advance (13393928, 147, [13393927, 4194271, 1048573, 52201, 499711, 2096893, 6152191]) [] noMarkedStates 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert114 : Dead 2096894 126 [2096893, 499711, 52201, 127, 751, 13183, 131071, 1048573] :=
  advance (2096894, 126, [2096893, 499711, 52201, 127, 751, 13183, 131071, 1048573]) [(13393928, 147, [13393927, 4194271, 1048573, 52201, 499711, 2096893, 6152191])] (consMarkedStates cert113 noMarkedStates) 9 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert115 : Dead 6152192 123 [6152191, 131071, 13183, 127, 61, 52201, 262111, 1048573] :=
  advance (6152192, 123, [6152191, 131071, 13183, 127, 61, 52201, 262111, 1048573]) [] noMarkedStates 9 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert116 : Dead 1048574 110 [1048573, 262111, 52201, 61, 127, 751, 13183, 131071] :=
  advance (1048574, 110, [1048573, 262111, 52201, 61, 127, 751, 13183, 131071]) [(6152192, 123, [6152191, 131071, 13183, 127, 61, 52201, 262111, 1048573])] (consMarkedStates cert115 noMarkedStates) 6 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert117 : Dead 524288 109 [524287, 131071, 13183, 751, 127, 61, 52201, 262111] :=
  advance (524288, 109, [524287, 131071, 13183, 751, 127, 61, 52201, 262111]) [(1048574, 110, [1048573, 262111, 52201, 61, 127, 751, 13183, 131071])] (consMarkedStates cert116 noMarkedStates) 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert118 : Dead 524222 91 [524221, 131071, 13183, 751, 127, 61, 52201] :=
  advance (524222, 91, [524221, 131071, 13183, 751, 127, 61, 52201]) [] noMarkedStates 6 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert119 : Dead 131072 85 [131071, 13183, 751, 127, 61, 8191, 52201] :=
  advance (131072, 85, [131071, 13183, 751, 127, 61, 8191, 52201]) [(2096894, 126, [2096893, 499711, 52201, 127, 751, 13183, 131071, 1048573]), (524288, 109, [524287, 131071, 13183, 751, 127, 61, 52201, 262111]), (524222, 91, [524221, 131071, 13183, 751, 127, 61, 52201])] (consMarkedStates cert114 (consMarkedStates cert117 (consMarkedStates cert118 noMarkedStates))) 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert120 : Dead 52202 68 [52201, 8191, 61, 127, 751, 13183] :=
  advance (52202, 68, [52201, 8191, 61, 127, 751, 13183]) [(131072, 85, [131071, 13183, 751, 127, 61, 8191, 52201])] (consMarkedStates cert119 noMarkedStates) 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert121 : Dead 31232 76 [31231, 8191, 607, 43, 127, 751, 13183] :=
  advance (31232, 76, [31231, 8191, 607, 43, 127, 751, 13183]) [] noMarkedStates 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert122 : Dead 13184 67 [13183, 751, 127, 61, 43, 607, 8191] :=
  advance (13184, 67, [13183, 751, 127, 61, 43, 607, 8191]) [(52202, 68, [52201, 8191, 61, 127, 751, 13183]), (31232, 76, [31231, 8191, 607, 43, 127, 751, 13183])] (consMarkedStates cert120 (consMarkedStates cert121 noMarkedStates)) 12 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert123 : Dead 8192 60 [8191, 607, 103, 43, 61, 127, 751] :=
  advance (8192, 60, [8191, 607, 103, 43, 61, 127, 751]) [(26162, 61, [26161, 751, 61, 43, 607, 8191]), (26162, 64, [26161, 8191, 607, 751, 20983]), (31232, 74, [31231, 8191, 103, 43, 127, 751, 19423]), (26162, 66, [26161, 8191, 43, 61, 751, 19423]), (20984, 68, [20983, 8191, 103, 127, 751, 19423]), (16382, 61, [16381, 751, 127, 61, 43, 103, 607]), (13184, 67, [13183, 751, 127, 61, 43, 607, 8191])] (consMarkedStates cert76 (consMarkedStates cert77 (consMarkedStates cert81 (consMarkedStates cert87 (consMarkedStates cert88 (consMarkedStates cert112 (consMarkedStates cert122 noMarkedStates))))))) 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert124 : Dead 7995392 86 [7995391, 52321, 6007, 607, 43, 131071] :=
  advance (7995392, 86, [7995391, 52321, 6007, 607, 43, 131071]) [] noMarkedStates 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert125 : Dead 131072 69 [131071, 61, 43, 607, 6007, 52321] :=
  advance (131072, 69, [131071, 61, 43, 607, 6007, 52321]) [(7995392, 86, [7995391, 52321, 6007, 607, 43, 131071])] (consMarkedStates cert124 noMarkedStates) 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert126 : Dead 26162 51 [26161, 61, 43, 607, 6007] :=
  advance (26162, 51, [26161, 61, 43, 607, 6007]) [(131072, 69, [131071, 61, 43, 607, 6007, 52321])] (consMarkedStates cert125 noMarkedStates) 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert127 : Dead 20984 53 [20983, 127, 103, 607, 6007] :=
  advance (20984, 53, [20983, 127, 103, 607, 6007]) [] noMarkedStates 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert128 : Dead 155384 58 [155383, 6007, 103, 43, 61, 127] :=
  advance (155384, 58, [155383, 6007, 103, 43, 61, 127]) [] noMarkedStates 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert129 : Dead 524288 91 [524287, 19423, 127, 61, 43, 103, 6007, 131071] :=
  advance (524288, 91, [524287, 19423, 127, 61, 43, 103, 6007, 131071]) [] noMarkedStates 11 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert130 : Dead 4194272 111 [4194271, 1048573, 499711, 19423, 127, 43, 1237441] :=
  advance (4194272, 111, [4194271, 1048573, 499711, 19423, 127, 43, 1237441]) [] noMarkedStates 9 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert131 : Dead 16777184 121 [16777183, 566911, 499711, 19423, 127, 6007, 4194271] :=
  advance (16777184, 121, [16777183, 566911, 499711, 19423, 127, 6007, 4194271]) [] noMarkedStates 9 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert132 : Dead 524288 104 [524287, 131071, 6007, 103, 43, 127, 19423, 499711] :=
  advance (524288, 104, [524287, 131071, 6007, 103, 43, 127, 19423, 499711]) [(4194272, 111, [4194271, 1048573, 499711, 19423, 127, 43, 1237441]), (16777184, 121, [16777183, 566911, 499711, 19423, 127, 6007, 4194271])] (consMarkedStates cert130 (consMarkedStates cert131 noMarkedStates)) 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert133 : Dead 131072 72 [131071, 6007, 103, 43, 61, 127, 19423] :=
  advance (131072, 72, [131071, 6007, 103, 43, 61, 127, 19423]) [(524288, 91, [524287, 19423, 127, 61, 43, 103, 6007, 131071]), (524288, 104, [524287, 131071, 6007, 103, 43, 127, 19423, 499711])] (consMarkedStates cert129 (consMarkedStates cert132 noMarkedStates)) 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert134 : Dead 6008 50 [6007, 607, 103, 43, 61, 127] :=
  advance (6008, 50, [6007, 607, 103, 43, 61, 127]) [(26162, 51, [26161, 61, 43, 607, 6007]), (20984, 53, [20983, 127, 103, 607, 6007]), (155384, 58, [155383, 6007, 103, 43, 61, 127]), (131072, 72, [131071, 6007, 103, 43, 61, 127, 19423])] (consMarkedStates cert126 (consMarkedStates cert127 (consMarkedStates cert128 (consMarkedStates cert133 noMarkedStates)))) 6 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert135 : Dead 31232 63 [31231, 751, 127, 103, 607, 5503] :=
  advance (31232, 63, [31231, 751, 127, 103, 607, 5503]) [] noMarkedStates 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert136 : Dead 752 47 [751, 127, 61, 43, 103, 607] :=
  advance (752, 47, [751, 127, 61, 43, 103, 607]) [(8192, 60, [8191, 607, 103, 43, 61, 127, 751]), (6008, 50, [6007, 607, 103, 43, 61, 127]), (31232, 63, [31231, 751, 127, 103, 607, 5503])] (consMarkedStates cert123 (consMarkedStates cert134 (consMarkedStates cert135 noMarkedStates))) 11 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert137 : Dead 608 43 [607, 103, 47, 43, 61, 127] :=
  advance (608, 43, [607, 103, 47, 43, 61, 127]) [(1952, 49, [1951, 103, 47, 43, 127, 1213]), (8192, 59, [8191, 607, 47, 43, 61, 127, 823]), (31232, 75, [31231, 5503, 607, 47, 127, 823, 8191]), (752, 47, [751, 127, 61, 43, 103, 607])] (consMarkedStates cert67 (consMarkedStates cert68 (consMarkedStates cert74 (consMarkedStates cert136 noMarkedStates)))) 7 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert138 : Dead 128 38 [127, 61, 19, 43, 47, 103] :=
  advance (128, 38, [127, 61, 19, 43, 47, 103]) [(1952, 50, [1951, 751, 43, 19, 127, 823]), (608, 43, [607, 103, 47, 43, 61, 127])] (consMarkedStates cert63 (consMarkedStates cert137 noMarkedStates)) 8 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert139 : Dead 62 28 [61, 13, 19, 43, 47] :=
  advance (62, 28, [61, 13, 19, 43, 47]) [(128, 38, [127, 61, 19, 43, 47, 103])] (consMarkedStates cert138 noMarkedStates) 12 (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert140 : Dead 47 23 [3, 13, 19, 31, 43] :=
  advance (47, 23, [3, 13, 19, 31, 43]) [(62, 24, [61, 43, 19, 13, 3]), (62, 28, [61, 13, 19, 43, 47])] (consMarkedStates cert59 (consMarkedStates cert139 noMarkedStates)) 6 (by decide +kernel)

end UnitaryGap43

open UnitaryGap43 Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro r hr W N hw
  rcases hr with rfl | rfl
  · dsimp only
    intro hd hs
    by_contra! hn
    apply cert58 W
    refine ⟨fun q hq => ⟨(hw q hq).1, lt_of_lt_of_le (by decide : 3 < 47) (hw q hq).2.1⟩,
      ?_, by decide, ?_, fun q hq hW => (hw q hW).2.2 hq, fun q hq => (hw q hq).2.1, ⟨N, ?_⟩, ?_, ?_⟩
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
    · intro q hq hW
      have h := (hw q hW).2.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      omega
    · have coeff : 3 * (84227*37/((37+1)/2^((37+1).factorization 2))) = ([3, 11, 13, 31, 37] : List ℕ).prod := by
        have hv : (37+1).factorization 2 = 1 := by
          rw [show 37+1 = 2^1*19 by decide, Nat.factorization_mul (by decide) (by decide),
            Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
            Nat.prime_two.factorization, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 19)]
          decide
        rw [hv]
        decide
      rw [← coeff]
      simpa only [Nat.mul_assoc] using hd
    · change 79691776 * _ < 84142773 * _ at hs
      change 4194304 * _ < 4428567 * _
      omega
    · change 8796093022208 * (84142773 * _) ≤ 8796093022209 * (79691776 * _) at hn
      change 8796093022208 * 4428567 * _ ≤ 8796093022209 * 4194304 * _
      omega
  · dsimp only
    intro hd hs
    by_contra! hn
    apply cert140 W
    refine ⟨fun q hq => ⟨(hw q hq).1, lt_of_lt_of_le (by decide : 3 < 47) (hw q hq).2.1⟩,
      ?_, by decide, ?_, fun q hq hW => (hw q hW).2.2 hq, fun q hq => (hw q hq).2.1, ⟨N, ?_⟩, ?_, ?_⟩
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
    · intro q hq hW
      have h := (hw q hW).2.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      omega
    · have coeff : 3 * (84227*43/((43+1)/2^((43+1).factorization 2))) = ([3, 13, 19, 31, 43] : List ℕ).prod := by
        have hv : (43+1).factorization 2 = 2 := by
          rw [show 43+1 = 2^2*11 by decide, Nat.factorization_mul (by decide) (by decide),
            Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
            Nat.prime_two.factorization, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 11)]
          decide
        rw [hv]
        decide
      rw [← coeff]
      simpa only [Nat.mul_assoc] using hd
    · change 92274688 * _ < 97787547 * _ at hs
      change 8388608 * _ < 8889777 * _
      omega
    · change 8796093022208 * (97787547 * _) ≤ 8796093022209 * (92274688 * _) at hn
      change 8796093022208 * 8889777 * _ ≤ 8796093022209 * 8388608 * _
      omega
