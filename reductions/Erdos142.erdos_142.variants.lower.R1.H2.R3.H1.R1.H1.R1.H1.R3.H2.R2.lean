import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R3
import Mathlib
/-!
Choose b=2^k and read a number minus one in base b². Within one block the
digits (b−1)(u+1), 0≤u<b, are complementary pairs of k-bit words: their
values run in an actual arithmetic progression of step b−1. Changing one
such digit preserves its binary Hamming weight. A progression-free set
must miss at least one replacement at every marked point and block.

The proof counts these witnesses and separates a lower-tail estimate for
independent blocks from the density bound for sets with a large loss under
one replacement. Only the latter input involves progression-free sets.
-/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R3_H2_R2
open Finset Filter Real Erdos142

/-- Lower-tail estimate for the count of complementary binary blocks in a word.
Each pair of k-bit blocks is a single base-b² digit, b = 2^k. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ m : ℕ, 1 ≤ m →
    let b := 2^k
    let h := m/(2*k)
    let good := (range b).image (fun u => (b-1)*(u+1))
    let hits := fun x : ℕ => ((range h).filter fun i => (x-1)/(b^2)^i % (b^2) ∈ good).card
    (((Icc 1 (2^m)).filter (fun x => 4*b*hits x ≤ h)).card : ℝ) ≤
      C*(2:ℝ)^m*exp (-c*(m:ℝ))

/-- Remaining density estimate for a set with a large loss under a single
replacement of a complementary block digit. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ m : ℕ, 1 ≤ m → ∀ A : Finset ℕ, A ⊆ Icc 1 (2^m) →
      (A : Set ℕ).IsAPOfLengthFree k →
      let b := 2^k
      (∃ i < m/(2*k), ∃ u < b, ∃ v < b,
        let P := (b^2)^i
        let z := (b-1)*(u+1)
        A.card ≤ 8*b^3 * (A.filter (fun x => (x-1)/P % (b^2) = z ∧
            x-z*P + (b-1)*(v+1)*P ∈ Icc 1 (2^m) ∧ x-z*P + (b-1)*(v+1)*P ∉ A)).card) →
      (A.card : ℝ) ≤ C*(2:ℝ)^m*exp (-c*(m:ℝ)^ε)

/-- Count incidences between points and marked blocks in two ways. If each
incidence has a witness of one of b² types, a single type and block takes a
positive fraction of the population. -/
lemma witness_count (A : Finset ℕ) (h b : ℕ) (hb : 0 < b)
    (mark : ℕ → ℕ → Prop) [DecidableRel mark] (bad : ℕ → ℕ → ℕ → Finset ℕ)
    (cover : ∀ x ∈ A, ∀ i < h, mark x i → ∃ u < b, ∃ v < b, x ∈ bad i u v) :
    A.card ≤ 2*(A.filter fun x => 4*b*((range h).filter (mark x)).card ≤ h).card ∨
    ∃ i < h, ∃ u < b, ∃ v < b, A.card ≤ 8*b^3*(bad i u v).card := by
  classical
  let w (x : ℕ) := ((range h).filter (mark x)).card
  let R := A.filter fun x => 4*b*w x ≤ h
  change A.card ≤ 2*R.card ∨ _
  by_cases hrare : A.card ≤ 2*R.card
  · exact Or.inl hrare
  right
  let T := A \ R
  have hcnt : T.card + R.card = A.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have hT : A.card < 2*T.card := by omega
  have hpos : 0 < h := by
    by_contra! hh
    have he : h=0 := by omega
    have hr : R=A := by simp [R,w,he]
    rw [hr] at hrare
    omega
  have hsum : h*T.card ≤ 4*b*(∑ x ∈ A, w x) := calc
    _ = ∑ _x ∈ T,h := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ T,4*b*w x := sum_le_sum fun x hx => by
      obtain ⟨hxA,hxR⟩ := mem_sdiff.mp hx
      exact Nat.le_of_lt (lt_of_not_ge (fun hh => hxR (mem_filter.mpr ⟨hxA,hh⟩)))
    _ ≤ ∑ x ∈ A,4*b*w x := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
    _ = _ := by rw [mul_sum]
  let S := (range h) ×ˢ ((range b) ×ˢ (range b))
  have hne : S.Nonempty := ⟨(0,0,0),by simp [S,hpos,hb]⟩
  let f (t : ℕ × ℕ × ℕ) := (bad t.1 t.2.1 t.2.2).card
  obtain ⟨⟨i,u,v⟩,his,hmax⟩ := S.exists_max_image f hne
  simp only [S,mem_product,mem_range] at his
  let M := (bad i u v).card
  have hf (j l t : ℕ) (hj : j<h) (hl : l<b) (ht : t<b) : (bad j l t).card ≤ M :=
    hmax (j,l,t) (by simp [S,hj,hl,ht])
  have hrow (j : ℕ) (hj : j<h) : (A.filter (fun x => mark x j)).card ≤ b*(b*M) := by
    let F (l : ℕ) := (range b).biUnion (fun t => bad j l t)
    have hsub : A.filter (fun x => mark x j) ⊆ (range b).biUnion F := by
      intro x hx
      obtain ⟨hxA,hxm⟩ := mem_filter.mp hx
      obtain ⟨l,hl,t,ht,hxt⟩ := cover x hxA j hj hxm
      exact mem_biUnion.mpr ⟨l,mem_range.mpr hl,mem_biUnion.mpr ⟨t,mem_range.mpr ht,hxt⟩⟩
    apply (card_le_card hsub).trans
    have hF (l : ℕ) (hl : l ∈ range b) : (F l).card ≤ b*M := by
      simpa only [card_range] using card_biUnion_le_card_mul (range b) (fun t => bad j l t) M
        (fun t ht => hf j l t hj (mem_range.mp hl) (mem_range.mp ht))
    simpa only [card_range] using card_biUnion_le_card_mul (range b) F (b*M) hF
  have htotal : (∑ x ∈ A,w x) ≤ h*(b*(b*M)) := calc
    _ = ∑ j ∈ range h,(A.filter fun x => mark x j).card := by
      simp only [w,card_filter]
      exact sum_comm
    _ ≤ ∑ _ ∈ range h,b*(b*M) := sum_le_sum fun j hj => hrow j (mem_range.mp hj)
    _ = _ := by simp
  refine ⟨i,his.1,u,his.2.1,v,his.2.2,?_⟩
  apply Nat.le_of_mul_le_mul_left (c:=h) _ hpos
  have hg := Nat.mul_le_mul_left (4*b) htotal
  have ht := Nat.mul_le_mul_left h (Nat.le_of_lt hT)
  change h*A.card ≤ h*(8*b^3*M)
  nlinarith only [hg,hsum,ht]

/-- A digit replacement stays inside the same complete block. -/
lemma replacement_inside {x N P Q z v : ℕ} (hx : x ∈ Icc 1 N)
    (hP : 0<P) (hQ : 0<Q) (hdiv : Q*P ∣ N) (hdigit : (x-1)/P % Q=z)
    (hv : v<Q) : x-z*P+v*P ∈ Icc 1 N := by
  obtain ⟨t,ht⟩ := hdiv
  obtain ⟨h1,hN⟩ := mem_Icc.mp hx
  let n := x-1
  let j := n/P/Q
  let r := n%P
  have hj : j<t := by
    dsimp [j]
    rw [Nat.div_div_eq_div_mul]
    apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos hP hQ)).mpr
    dsimp [n]
    have he : t*(P*Q)=N := by rw [ht];ring
    omega
  have hr : r<P := Nat.mod_lt _ hP
  have h1' := Nat.mod_add_div n P
  have h2' := Nat.mod_add_div (n/P) Q
  change n/P%Q=z at hdigit
  rw [hdigit] at h2'
  have hparts : x=1+(j*Q)*P+z*P+r := by
    change z+Q*j=n/P at h2'
    change r+P*(n/P)=n at h1'
    rw [← h2'] at h1'
    have hx1 : n+1=x := by dsimp [n];omega
    nlinarith only [h1',hx1]
  have hsum : x-z*P=1+(j*Q)*P+r := by omega
  rw [hsum]
  refine mem_Icc.mpr ⟨by omega,?_⟩
  have hvp := Nat.mul_le_mul_right P (show v+1≤Q by omega)
  have hjp := Nat.mul_le_mul_right (Q*P) (show j+1≤t by omega)
  nlinarith only [hr,hvp,hjp,ht]

lemma weaken_exp {x c c' e e' : ℝ} (hx : 1 ≤ x) (hc : 0 ≤ c') (hcc : c' ≤ c)
    (hee : e' ≤ e) : exp (-c*x^e) ≤ exp (-c'*x^e') := by
  apply exp_le_exp.mpr
  have h := mul_le_mul hcc (Real.rpow_le_rpow_of_exponent_le hx hee)
    (Real.rpow_nonneg (by linarith : 0 ≤ x) _) (hc.trans hcc)
  linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R3.H2 := by
  intro tail boundary k hk
  obtain ⟨C₁,c₁,hC₁,hc₁,hout⟩ := tail k hk
  obtain ⟨C₂,c₂,e,hC₂,hc₂,he,hbound⟩ := boundary k hk
  let c := min c₁ c₂
  let ε := min (1:ℝ) e
  let C := max (2*C₁) C₂
  have hc : 0 < c := lt_min hc₁ hc₂
  have hC : 0 < C := hC₂.trans_le (le_max_right _ _)
  refine ⟨C,c,ε,hC,hc,lt_min zero_lt_one he,?_⟩
  intro m hm
  let W := C*(2:ℝ)^m*exp (-c*(m:ℝ)^ε)
  have hW : 0 ≤ W := by dsimp [W];positivity
  have hn : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hnat : r k (2^m) ≤ ⌊W⌋₊ := by
    unfold r Set.IsAPOfLengthFree.maxCard
    apply csSup_le'
    rintro _ ⟨A,hA,hfree,rfl⟩
    apply Nat.le_floor
    let b : ℕ := 2^k
    let h := m/(2*k)
    let P (i : ℕ) := (b^2)^i
    let z (u : ℕ) := (b-1)*(u+1)
    let good := (range b).image z
    let mark (x i : ℕ) := (x-1)/(P i) % (b^2) ∈ good
    let bad (i u v : ℕ) := A.filter (fun x => (x-1)/P i % (b^2) = z u ∧
        x-z u*P i + z v*P i ∈ Icc 1 (2^m) ∧ x-z u*P i + z v*P i ∉ A)
    have hb : 0<b := by dsimp [b];positivity
    have hkb : k ≤ b := Nat.le_of_lt (Nat.lt_two_pow_self)
    have hno := (OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R3.apFree_iff (by omega : 1<k)).mp hfree
    have cov (x : ℕ) (hx : x∈A) (i : ℕ) (hi : i<h) (hmk : mark x i) :
        ∃ u<b, ∃ v<b, x∈bad i u v := by
      obtain ⟨u,hu,heq⟩ := mem_image.mp hmk
      refine ⟨u,mem_range.mp hu,?_⟩
      by_contra! H
      let d := (b-1)*P i
      have hd : 0 < d := Nat.mul_pos (by omega) (by dsimp [P];positivity)
      apply hno
      refine ⟨x-z u*P i+d,d,hd,?_⟩
      intro j hj
      have hnmem := H j (hj.trans_le hkb)
      have hmemb : x-z u*P i+z j*P i ∈ A := by
        by_contra hh
        have hpdiv : b^2*P i ∣ 2^m := by
          have he : b^2*P i = 2^((i+1)*(2*k)) := by
            dsimp [P,b]
            rw [← pow_succ']
            simp only [← pow_mul]
            congr 1
            ring
          rw [he]
          have hi' : i + 1 ≤ m / (2 * k) := hi
          exact pow_dvd_pow 2 ((Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mp hi')
        have hz : z j<b^2 := by
          have hmul := Nat.mul_le_mul_left (b-1) (show j+1≤b by omega)
          have hh' := Nat.mul_lt_mul_of_pos_right (show b-1<b by omega) hb
          dsimp [z];nlinarith only [hmul,hh']
        have hend := replacement_inside (hA hx) (by dsimp [P];positivity : 0<P i)
          (by positivity : 0<b^2) hpdiv heq.symm hz
        exact hnmem (mem_filter.mpr ⟨hx,heq.symm,hend,hh⟩)
      have hcalc : x-z u*P i + d + j*d = x-z u*P i + z j*P i := by dsimp [d,z];ring
      exact hcalc.symm ▸ hmemb
    rcases witness_count A h b hb mark bad cov with hrare | hbreak
    · let rare (x : ℕ) := 4*b*((range h).filter (mark x)).card ≤ h
      have hle : (A.filter rare).card ≤ ((Icc 1 (2^m)).filter rare).card :=
        card_le_card (filter_subset_filter _ hA)
      have hl : (A.card : ℝ) ≤ 2*(((Icc 1 (2^m)).filter rare).card : ℝ) := by
        exact_mod_cast hrare.trans (Nat.mul_le_mul_left 2 hle)
      have ht := hout m hm
      change (((Icc 1 (2^m)).filter rare).card : ℝ) ≤ C₁*2^m*exp (-c₁*(m:ℝ)) at ht
      have hweak := weaken_exp hn hc.le (min_le_left c₁ c₂) (min_le_left (1:ℝ) e)
      rw [Real.rpow_one] at hweak
      calc
        (A.card : ℝ) ≤ (2*C₁)*(2:ℝ)^m*exp (-c₁*(m:ℝ)) := by linarith
        _ ≤ W := by
          dsimp only [W]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hweak
            (exp_pos _).le (by positivity)
    · obtain ⟨i,hi,u,hu,v,hv,hsize⟩ := hbreak
      have hB := hbound m hm A hA hfree ⟨i,hi,u,hu,v,hv,hsize⟩
      apply hB.trans
      dsimp only [W]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        (weaken_exp hn hc.le (min_le_right c₁ c₂) (min_le_right (1:ℝ) e))
        (exp_pos _).le (by positivity)
  exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hW)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R3_H2_R2
