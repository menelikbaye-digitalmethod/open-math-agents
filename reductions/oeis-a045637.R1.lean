import OMAStatements.S_oeis_a045637

namespace OMA.R_oeis_a045637_R1

open OMA.S_oeis_a045637 Finset

/-- A lower bound along a subsequence for the explicit normalized Euler products. -/
def H1 : Prop := ∀ B : ℕ, ∃ j : ℕ, B<j ∧
  (1/10 : ℝ) ≤ ∏ i ∈ (range j).filter (fun i => (i+2).Prime),
    (((i+2)*((i+2)-(if (i+2)%4=1 then 3 else 1)) : ℕ) : ℝ) / ((i+1 : ℕ) : ℝ)^2

/-- A lower estimate for joint prime powers on (X,2X], at scale X^(5/6),
weighted by the normalized local densities for the two polynomials. -/
def H2 : Prop := ∃ J : ℕ, ∀ j ≥ J,
  let b : ℕ := 2^j
  let V := ∏ i ∈ (range j).filter (fun i => (i+2).Prime),
    (((i+2)*(univ.filter (fun t : ZMod (i+2) => t*(t^2+4)≠0)).card : ℕ) : ℝ) /
      ((i+1 : ℕ) : ℝ)^2
  (b : ℝ)^5 * V ≤ (((Ioc (b^6) (2*b^6)).filter (fun n => IsPrimePow n ∧ IsPrimePow (n^2+4))).card : ℝ)

lemma count_two : (univ.filter (fun x : ZMod 2 => x*(x^2+4)≠0)).card = 1 := by decide

/-- Exact local count, including characteristic two. -/
lemma local_count (q : ℕ) [NeZero q] (prime : q.Prime) :
    (univ.filter (fun x : ZMod q => x*(x^2+4)≠0)).card =
      q-(if q%4=1 then 3 else 1) := by
  by_cases eq : q=2
  · subst q; exact count_two
  let : Fact q.Prime := ⟨prime⟩
  have two : (2 : ZMod q)≠0 := by
    intro h
    have d := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    exact eq ((Nat.prime_two.eq_one_or_self_of_dvd q d).resolve_left prime.ne_one)
  let bad := univ.filter (fun x : ZMod q => x*(x^2+4)=0)
  have total := card_filter_add_card_filter_not (s:=(univ : Finset (ZMod q))) (fun x => x*(x^2+4)=0)
  change bad.card + _ = _ at total
  rw [card_univ,ZMod.card] at total
  by_cases split : q%4=1
  · obtain ⟨i,hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p:=q)).mpr (by omega : q%4≠3)
    let u := 2*i
    have sq : u^2 = -4 := by dsimp [u]; linear_combination -4*hi
    have un : u≠0 := by
      intro h
      have z : (2 : ZMod q)^2=0 := by rw [h] at sq; linear_combination sq
      exact (pow_ne_zero 2 two) z
    have opp : u≠ -u := by
      intro h
      exact (mul_ne_zero two un) (by linear_combination h)
    have roots : bad = {0,u,-u} := by
      ext x
      simp only [bad,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,mul_eq_zero]
      apply or_congr_right
      rw [← sq_eq_sq_iff_eq_or_eq_neg,sq]
      constructor <;> intro h <;> linear_combination h
    have c : bad.card=3 := by rw [roots]; simp [un,Ne.symm un,opp]
    rw [if_pos split]
    exact Nat.eq_sub_of_add_eq (by simpa only [c,Nat.add_comm] using total)
  · obtain ⟨t,ht⟩ := prime.odd_of_ne_two eq
    have three : q%4=3 := by omega
    have roots : bad={0} := by
      ext x
      simp only [bad,mem_filter,mem_univ,true_and,mem_singleton,mul_eq_zero,or_iff_left_iff_imp]
      intro hx
      exact ((ZMod.mod_four_ne_three_of_sq_eq_neg_sq' two (show x^2 = -(2:ZMod q)^2 by
        linear_combination hx)) three).elim
    have c : bad.card=1 := by simp [roots]
    rw [if_neg split]
    exact Nat.eq_sub_of_add_eq (by simpa only [c,Nat.add_comm] using total)

lemma no_square {n z : ℕ} (h : 2≤n) : z^2 ≠ n^2+4 := by
  intro eq
  rcases le_or_gt z n with le | gt
  · have := Nat.pow_le_pow_left le 2
    omega
  · have := Nat.pow_le_pow_left (show n+1≤z from gt) 2
    nlinarith

/-- A joint prime-power pair with a composite input or output consumes a
point of one of two finite rectangles. -/
lemma extract_prime {j : ℕ} (b : ℕ) (eb : b=2^j) (T : Finset ℕ)
    (test : ∀ n ∈ T, b^6<n ∧ n≤2*b^6 ∧ IsPrimePow n ∧ IsPrimePow (n^2+4))
    (many : 2*(3*b^4)*(12*j+5)<T.card) : ∃ n ∈ T, n.Prime ∧ (n^2+4).Prime := by
  let G := ((range (3*b^4)) ×ˢ (range (12*j+5))).image (fun t : ℕ × ℕ => t.1^t.2)
  have bp : 1≤b := eb ▸ Nat.one_le_pow _ _ (by decide)
  have b6 : 1≤b^6 := Nat.one_le_pow _ _ bp
  have b12 : 1≤b^12 := Nat.one_le_pow _ _ bp
  have expEq : 2^(12*j+5)=32*b^12 := by
    rw [show 12*j+5=j*12+5 by omega,pow_add,pow_mul,← eb]
    ring
  have power {n m : ℕ} (hn : n ∈ T) (which : m=n ∨ m=n^2+4) (pp : IsPrimePow m) (bad : ¬m.Prime) :
      m ∈ G := by
    obtain ⟨lo,up,_,_⟩ := test n hn
    have out := Nat.pow_le_pow_left up 2
    have inner := Nat.pow_le_pow_right bp (by decide : 6≤12)
    have big : m < 2^(12*j+5) := by
      rw [expEq]
      rcases which with rfl | rfl <;> nlinarith only [up,out,inner,b12]
    obtain ⟨p,e,hp,he,eq⟩ := (isPrimePow_nat_iff m).mp pp
    have e2 : 2≤e := by
      by_contra! small
      have : e=1 := by omega
      have same : p=m := by simpa [this] using eq
      exact bad (same ▸ hp)
    have exp : e<12*j+5 := by
      by_contra! ge
      have h := (Nat.pow_le_pow_right (by decide : 0<2) ge).trans (Nat.pow_le_pow_left hp.two_le e)
      omega
    have base : p<3*b^4 := by
      by_contra! ge
      rcases which with rfl | rfl
      · have low := (Nat.pow_le_pow_left ge 2).trans (Nat.pow_le_pow_right hp.pos e2)
        have bk := Nat.pow_le_pow_right bp (by decide : 6≤8)
        nlinarith only [eq,low,bk,up,b6]
      · have e3 : 3≤e := by
          by_contra! less
          have same : e=2 := by omega
          exact no_square (by omega : 2≤n) (by simpa [same] using eq)
        have low := (Nat.pow_le_pow_left ge 3).trans (Nat.pow_le_pow_right hp.pos e3)
        nlinarith only [eq,low,out,b12]
    exact mem_image.mpr ⟨(p,e),mem_product.mpr ⟨mem_range.mpr base,mem_range.mpr exp⟩,eq⟩
  by_contra! bad
  have size := card_image_le (s:=range (3*b^4) ×ˢ range (12*j+5)) (f:=fun t : ℕ × ℕ => t.1^t.2)
  change G.card ≤ _ at size
  simp only [card_product,card_range] at size
  have c₁ := card_le_card (show T.filter (fun n => ¬n.Prime) ⊆ G by
    intro n hn
    obtain ⟨ht,hc⟩ := mem_filter.mp hn
    exact power ht (Or.inl rfl) (test n ht).2.2.1 hc)
  have c₂ := card_le_card_of_injOn (s:=T.filter Nat.Prime) (t:=G) (fun n => n^2+4)
    (by
      intro n hn
      obtain ⟨ht,hp⟩ := mem_filter.mp hn
      exact power ht (Or.inr rfl) (test n ht).2.2.2 (bad n ht hp))
    (fun u _ v _ eq => (Nat.pow_left_inj (by decide : 2≠0)).mp (Nat.add_right_cancel eq))
  have sum := card_filter_add_card_filter_not (s:=T) Nat.Prime
  nlinarith only [sum,c₁,c₂,size,many]

lemma exponential {j : ℕ} (h : 20≤j) : 60*(12*j+5)<2^j := by
  induction j,h using Nat.le_induction with
  | base => decide
  | succ j hj ih => rw [pow_succ]; omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a045637.main := by
  intro localProduct supply
  obtain ⟨J,hJ⟩ := supply
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨j,hj,positive⟩ := localProduct (max (max B J) 20)
  let b : ℕ := 2^j
  let T := (Ioc (b^6) (2*b^6)).filter (fun n => IsPrimePow n ∧ IsPrimePow (n^2+4))
  let V := ∏ i ∈ (range j).filter (fun i => (i+2).Prime),
    (((i+2)*((i+2)-(if (i+2)%4=1 then 3 else 1)) : ℕ) : ℝ) / ((i+1 : ℕ) : ℝ)^2
  change (1/10:ℝ)≤V at positive
  have supply' : (b : ℝ)^5*V ≤ (T.card : ℝ) := by
    have h := hJ j (by omega)
    dsimp only at h
    have eq := prod_congr (s₁:=(range j).filter (fun i => (i+2).Prime)) rfl (fun i hi =>
      show (((i+2)*(univ.filter (fun t : ZMod (i+2) => t*(t^2+4)≠0)).card : ℕ) : ℝ) /
        ((i+1 : ℕ) : ℝ)^2 = _ by rw [local_count _ (mem_filter.mp hi).2])
    rwa [eq] at h
  have cmp := mul_le_mul_of_nonneg_left positive (by positivity : 0≤(b:ℝ)^5)
  have large : b^5 ≤ 10*T.card := by
    exact_mod_cast (show (b:ℝ)^5 ≤ 10*(T.card:ℝ) by linarith)
  have pos : 0<b := by dsimp [b]; positivity
  have gap := Nat.mul_lt_mul_of_pos_right (exponential (j:=j) (by omega)) (pow_pos pos 4)
  change 60*(12*j+5)*b^4 < b*b^4 at gap
  have many : 2*(3*b^4)*(12*j+5)<T.card := by nlinarith only [gap,large]
  obtain ⟨n,hn,hp,hq⟩ := extract_prime b rfl T (fun n hn => by
    obtain ⟨h,h₁,h₂⟩ := mem_filter.mp hn
    exact ⟨(mem_Ioc.mp h).1,(mem_Ioc.mp h).2,h₁,h₂⟩) many
  have lo := (mem_Ioc.mp (mem_filter.mp hn).1).1
  have bj : j<b := Nat.lt_two_pow_self
  have b6 : b≤b^6 := by simpa using (Nat.pow_le_pow_right pos (by decide : 1≤6))
  have Bn : B<n := by omega
  exact ⟨n^2+4,⟨hq,n,hp,rfl⟩,Bn.trans_le (by nlinarith [Nat.le_mul_self n])⟩

end OMA.R_oeis_a045637_R1
