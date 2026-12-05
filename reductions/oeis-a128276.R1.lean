import OMAStatements.S_oeis_a128276

namespace PrimeGenerating
open OMA.S_oeis_a128276

/-- At every prime there is one input that simultaneously avoids all factor-pair forms. -/
theorem local_input {N : ℕ} (evenN : 2 ∣ N) (sf : Squarefree N)
    {p : ℕ} (hp : p.Prime) :
    ∃ x : ℕ, ¬p ∣ x ∧ ∀ d e : ℕ, d*e=N → ¬p ∣ d*x+e := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases divides : p ∣ N
  · refine ⟨1, hp.not_dvd_one, ?_⟩
    intro d e h bad
    rw [mul_one] at bad
    have hc := Nat.coprime_of_squarefree_mul (h ▸ sf)
    have both : p ∣ d ∧ p ∣ e := by
      rcases hp.dvd_mul.mp (h ▸ divides) with hd | he
      · exact ⟨hd,(Nat.dvd_add_iff_right hd).mpr bad⟩
      · exact ⟨(Nat.dvd_add_iff_left he).mpr bad,he⟩
    exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd both.1 both.2)
  · have char_ne : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      rintro rfl
      exact divides evenN
    obtain ⟨z,hz⟩ := FiniteField.exists_nonsquare char_ne
    have hn : (N : ZMod p) ≠ 0 := fun h => divides ((ZMod.natCast_eq_zero_iff _ _).mp h)
    let x : ZMod p := -z / N
    have eqx : (N : ZMod p)*x = -z := by dsimp [x]; field_simp
    refine ⟨x.val, ?_, ?_⟩
    · intro h
      have hh := (ZMod.natCast_eq_zero_iff _ _).mpr h
      rw [ZMod.natCast_zmod_val] at hh
      apply hz
      have zz : z = 0 := by rw [hh,mul_zero] at eqx; exact neg_eq_zero.mp eqx.symm
      rw [zz]; exact IsSquare.zero
    · intro d e h bad
      have he : (d : ZMod p)*e=N := by rw [← Nat.cast_mul,h]
      have hb := (ZMod.natCast_eq_zero_iff _ _).mpr bad
      push_cast at hb
      rw [ZMod.natCast_zmod_val] at hb
      refine hz ⟨(e : ZMod p), ?_⟩
      linear_combination eqx + x * he - (e : ZMod p)*hb

/-- Dickson applies with any finite indexing type. -/
private theorem tuple {ι : Type} [Fintype ι] (hyp : PrimeKTuple)
    (a b : ι → ℕ) (ha : ∀ i, 0 < a i)
    (loc : ∀ p : ℕ, p.Prime → ∃ x : ℕ, ∀ i, ¬p ∣ a i*x+b i) :
    Set.Infinite {x : ℕ | ∀ i, (a i*x+b i).Prime} := by
  classical
  let E := Fintype.equivFin ι
  have hh := hyp _ (fun j => a (E.symm j)) (fun j => b (E.symm j))
    (fun j => ha _) (by
      intro p hp
      obtain ⟨x,hx⟩ := loc p hp
      refine ⟨x,?_⟩
      intro h
      obtain ⟨j,_,hj⟩ := (Nat.prime_iff.mp hp |>.dvd_finsetProd_iff _).mp h
      exact hx _ hj)
  exact hh.mono (fun x h i => by simpa using h (E i))

/-- Every even squarefree base has arbitrarily large prime extensions under Dickson. -/
theorem extensions (hyp : PrimeKTuple) {N : ℕ} (hn : 0 < N) (evenN : 2 ∣ N)
    (sf : Squarefree N) (bound : ℕ) :
    ∃ q > bound, q.Prime ∧ ∀ d e : ℕ, d*e = N*q → (d+e).Prime := by
  classical
  let D := {d // d ∈ N.divisors}
  let a : Option D → ℕ := fun i => i.elim 1 (fun d => d.val)
  let b : Option D → ℕ := fun i => i.elim 0 (fun d => N/d.val)
  have h := tuple hyp a b (by
    intro i
    cases i with
    | none => exact Nat.zero_lt_one
    | some d => exact Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp d.prop).1 hn)
    (by
      intro p hp
      obtain ⟨x,hx,hl⟩ := local_input evenN sf hp
      refine ⟨x,?_⟩
      intro i
      cases i with
      | none => simpa [a,b] using hx
      | some d => exact hl _ _ (Nat.mul_div_cancel' (Nat.mem_divisors.mp d.prop).1))
  obtain ⟨q,hq,hgt⟩ := h.exists_gt bound
  have qp : q.Prime := by simpa [a,b] using hq none
  refine ⟨q,hgt,qp,?_⟩
  have form : ∀ t u : ℕ, t*u=N → (t*q+u).Prime := by
    intro t u htu
    have htd : t ∣ N := ⟨u,htu.symm⟩
    have hpart := hq (some ⟨t,Nat.mem_divisors.mpr ⟨htd,hn.ne'⟩⟩)
    change (t*q+N/t).Prime at hpart
    rwa [← htu,Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos htd hn)] at hpart
  intro d e heq
  have hdq : q ∣ d*e := heq ▸ Nat.dvd_mul_left _ _
  rcases qp.dvd_mul.mp hdq with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · have hh : (t*e)*q=N*q := by simpa only [mul_comm,mul_left_comm,mul_assoc] using heq
    simpa only [mul_comm q t] using form t e (Nat.mul_right_cancel qp.pos hh)
  · have hh : (t*d)*q=N*q := by simpa only [mul_comm,mul_left_comm,mul_assoc] using heq
    simpa only [mul_comm q t,add_comm d] using form t d (Nat.mul_right_cancel qp.pos hh)

theorem conditional (hyp : PrimeKTuple) :
    ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, OddPrimeProduct n m ∧ Good m := by
  have all : ∀ n : ℕ, ∃ m : ℕ, Odd m ∧ m.primeFactorsList.length = n ∧
      Squarefree (2*m) ∧ Good m := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, by decide, by simp, by simpa using Nat.squarefree_two, ?_⟩
      intro d hd
      have hh := Nat.prime_two.eq_one_or_self_of_dvd d (by simpa using hd)
      rcases hh with rfl | rfl <;> decide
    | succ n ih =>
      obtain ⟨m,oddm,len,sf,_⟩ := ih
      have hm : 0 < m := by obtain ⟨j,hj⟩ := oddm; omega
      obtain ⟨q,hq,qp,forms⟩ := extensions hyp (by omega : 0 < 2*m) (dvd_mul_right 2 m) sf (2*m)
      have cop := (qp.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le.mpr hq) (Nat.le_of_dvd (by omega) h))).symm
      refine ⟨m*q,oddm.mul (qp.odd_of_ne_two (by omega)), ?_, ?_, ?_⟩
      · rw [(Nat.perm_primeFactorsList_mul hm.ne' qp.ne_zero).length_eq,
          List.length_append,Nat.primeFactorsList_prime qp,len]
        rfl
      · rw [← mul_assoc, Nat.squarefree_mul cop]
        exact ⟨sf,(Nat.prime_iff.mp qp).squarefree⟩
      · intro d hd
        apply forms
        rw [mul_assoc]
        exact Nat.mul_div_cancel' hd
  intro n _
  obtain ⟨m,h1,h2,_,h3⟩ := all n
  exact ⟨m,⟨h1,h2⟩,h3⟩

end PrimeGenerating

namespace OMA.R_oeis_a128276_R1
open OMA.S_oeis_a128276

theorem squarefree_of_good {m : ℕ} (hm : 0 < m) (h : Good m) : Squarefree m := by
  refine Nat.squarefree_iff_prime_squarefree.mpr ?_
  rintro p hp ⟨k,hk⟩
  have hkpos : 0 < k := by by_contra! h0; simp [show k=0 by omega] at hk; omega
  have eq : p*(2*p*k)=2*m := by rw [hk]; ring
  have dvd : p ∣ 2*m := ⟨_,eq.symm⟩
  have pp := h p dvd
  rw [← Nat.eq_div_of_mul_eq_right hp.ne_zero eq] at pp
  have pd : p ∣ p+(2*p*k) := dvd_add (dvd_refl p) (by use 2*k; ring)
  rcases pp.eq_one_or_self_of_dvd p pd with bad | bad
  · exact hp.ne_one bad
  · have hp0 := hp.pos
    have hpos : 0 < 2*p*k := by positivity
    omega

/-- The three smallest odd prime factors are 3, 5 and 7. -/
def H1 : Prop := ∀ r q : ℕ, r.Prime → q.Prime → 7 < r → r < q →
  105*r*q ≤ 2*10^9 → ∃ d e t : ℕ, d*e=210*r*q ∧ 2 ≤ t ∧ t ≤ 229 ∧ t < d+e ∧ t ∣ d+e

/-- All other strictly increasing five-tuples of odd primes. -/
def H2 : Prop := ∀ a b c r q : ℕ, a.Prime → b.Prime → c.Prime → r.Prime → q.Prime →
  3 ≤ a → a < b → b < c → c < r → r < q → (a ≠ 3 ∨ b ≠ 5 ∨ c ≠ 7) →
  a*b*c*r*q ≤ 2*10^9 → ∃ d e t : ℕ, d*e=2*(a*b*c*r*q) ∧ 2 ≤ t ∧ t ≤ 229 ∧ t < d+e ∧ t ∣ d+e

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a128276.main := by
  intro first rest
  refine ⟨?_,PrimeGenerating.conditional⟩
  intro m bound oddprod good
  obtain ⟨oddm,hl⟩ := oddprod
  have hm : 0 < m := by obtain ⟨z,hz⟩ := oddm; omega
  have sf := squarefree_of_good hm good
  have distinct := (Nat.squarefree_iff_nodup_primeFactorsList hm.ne').mp sf
  have sorted := (Nat.primeFactorsList_sorted m).pairwise
  have product := Nat.prod_primeFactorsList hm.ne'
  have plist : ∀ u ∈ m.primeFactorsList, Nat.Prime u := fun u h => Nat.prime_of_mem_primeFactorsList h
  obtain ⟨a,l₁,ha,hl⟩ := List.length_eq_succ_iff.mp hl
  obtain ⟨b,l₂,hb,hl⟩ := List.length_eq_succ_iff.mp hl
  obtain ⟨c,l₃,hc,hl⟩ := List.length_eq_succ_iff.mp hl
  obtain ⟨r,l₄,hr,hl⟩ := List.length_eq_succ_iff.mp hl
  obtain ⟨q,l₅,hq,hl⟩ := List.length_eq_succ_iff.mp hl
  have hnil := List.length_eq_zero_iff.mp hl
  rw [← ha,← hb,← hc,← hr,← hq,hnil] at distinct sorted product plist
  simp [List.pairwise_cons] at distinct sorted
  have pa := plist a (by simp)
  have pb := plist b (by simp)
  have pc := plist c (by simp)
  have pr := plist r (by simp)
  have pq := plist q (by simp)
  simp only [List.prod_cons,List.prod_nil,mul_one] at product
  have eqm : a*b*c*r*q=m := by simpa only [mul_assoc] using product
  have na : a ≠ 2 := by
    rintro rfl
    obtain ⟨z,hz⟩ := oddm
    omega
  have age : 3 ≤ a := by have := pa.two_le; omega
  have ord : a<b ∧ b<c ∧ c<r ∧ r<q := by grind
  have obs : ∃ d e t : ℕ, d*e=2*m ∧ 2 ≤ t ∧ t ≤ 229 ∧ t < d+e ∧ t ∣ d+e := by
    by_cases special : a=3 ∧ b=5 ∧ c=7
    · obtain ⟨rfl,rfl,rfl⟩ := special
      have eqm' : 105*r*q=m := eqm
      rw [← eqm'] at bound ⊢
      convert first r q pr pq ord.2.2.1 ord.2.2.2 bound using 1
      ring_nf
    · rw [← eqm] at bound ⊢
      exact rest a b c r q pa pb pc pr pq age ord.1 ord.2.1 ord.2.2.1 ord.2.2.2
        (by tauto) bound
  obtain ⟨d,e,t,hde,ht,_,hlt,hdiv⟩ := obs
  have hd : d ≠ 0 := by rintro rfl; simp at hde; omega
  have pp := good d ⟨e,hde.symm⟩
  rw [← Nat.eq_div_of_mul_eq_right hd hde] at pp
  rcases pp.eq_one_or_self_of_dvd t hdiv with ht'|ht' <;> omega

end OMA.R_oeis_a128276_R1
