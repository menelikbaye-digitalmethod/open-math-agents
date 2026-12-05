import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1_H1_R1

/-!
# Dyadic three-window correlation from six-step runs of popular residues

For modulus Q = 2^h, trim the last twelve endpoints from the first six-integer
window. Translation by 6k embeds the trimmed window in block k for k = 0,1,2,
without changing any of the three-factor tests. These injections respect a shift
in residue when the new residue is below Q.

H1 is positive upper density for a single window. H2 is a one-step additive
criterion on its popular residues: some subset has more forward edges of length
six than half its cardinality, by a positive proportion of Q. Inclusion-exclusion
then gives a positive proportion of three-term runs. Each run supplies three large
fibres of the original blocks at the same residue. The averaging and transfer
are proved below.
-/

-- Reduction Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R2.H1.R1.H1.R1.H1.R1 of step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R2.H1.R1.H1.R1.H1
-- Credit: @dotneet
namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1

open Finset
open scoped Classical
/-- A positive density of endpoints of just one six-integer window on unbounded scales. -/
def H1 : Prop :=
  ∀ K : ℕ, 0 < K →
  let G (h : ℕ) := (range (2^(2*h)-12)).filter (fun n => 18≤n ∧ ∀ i<6,
    let x := n-i
    let Y := Nat.sqrt (2*2^(2*h))+1
    ∃ a b c : ℕ, a*b*c=x ∧ a^2≤2*x ∧ b^2≤2*x ∧ c^2≤2*x ∧
      K^2<a ∧ K^2<b ∧ K^2<c ∧ K*a<Y ∧ K*b<Y ∧ K*c<Y ∧ K*Y<a*b ∧ K*Y<b*c ∧ K*Y<c*a)
  ∃ c : ℕ, 0 < c ∧ ∀ L : ℕ, ∃ h ≥ L, (2^h)^2 ≤ c*(G h).card

/-- One-step popularity on dense scales. A run of three or more consecutive vertices in
the step-six graph contributes strictly more than half as many edges as vertices. -/
def H2 : Prop :=
  ∀ K : ℕ, 0 < K →
  let G (h : ℕ) := (range (2^(2*h)-12)).filter (fun n => 18≤n ∧ ∀ i<6,
    let x := n-i
    let Y := Nat.sqrt (2*2^(2*h))+1
    ∃ a b c : ℕ, a*b*c=x ∧ a^2≤2*x ∧ b^2≤2*x ∧ c^2≤2*x ∧
      K^2<a ∧ K^2<b ∧ K^2<c ∧ K*a<Y ∧ K*b<Y ∧ K*c<Y ∧ K*Y<a*b ∧ K*Y<b*c ∧ K*Y<c*a)
  let T (a h : ℕ) := (range (2^h)).filter (fun r =>
    2^h ≤ a * ((G h).filter (fun n => n % 2^h = r)).card)
  ∀ a : ℕ, 0 < a → (∀ L : ℕ, ∃ h ≥ L, 2^h ≤ a*(T a h).card) →
  ∃ b : ℕ, 0 < b ∧ ∀ L : ℕ, ∃ h ≥ L, ∃ U ⊆ T a h,
    2^h + b*U.card ≤ 2*b*(U.filter (fun r => r+6 ∈ U)).card

/-- Positive density in a square interval yields many residue classes with large fibres. -/
theorem popular_fibres (Q c : ℕ) (hQ : 0 < Q) (G : Finset ℕ)
    (hG : G ⊆ range (Q^2)) (mass : Q^2 ≤ c * G.card) :
    Q ≤ (2*c) * ((range Q).filter fun r => Q ≤ (2*c)*((G.filter fun n => n%Q=r).card)).card := by
  let g := fun r => (G.filter fun n => n%Q=r).card
  let T := (range Q).filter fun r => Q ≤ (2*c)*g r
  have hg (r : ℕ) : g r ≤ Q := by
    rw [← card_range Q]
    apply card_le_card_of_injOn (fun n => n/Q)
    · intro n hn
      obtain ⟨hnG,_⟩ := mem_filter.mp hn
      apply mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul hQ).mpr
      simpa [pow_two] using mem_range.mp (hG hnG)
    · intro n hn m hm eq
      have en := (mem_filter.mp hn).2
      have em := (mem_filter.mp hm).2
      change n/Q=m/Q at eq
      have kn := Nat.mod_add_div n Q
      have km := Nat.mod_add_div m Q
      rw [eq,en] at kn
      rw [em] at km
      omega
  have sumg : G.card = ∑ r ∈ range Q, g r :=
    card_eq_sum_card_fiberwise (fun n _ => mem_range.mpr (Nat.mod_lt n hQ))
  have bound : (2*c)*G.card ≤ Q^2 + (2*c*Q)*T.card := by
    rw [sumg, Finset.mul_sum]
    calc
      _ ≤ ∑ r ∈ range Q, (Q + if Q ≤ (2*c)*g r then (2*c)*Q else 0) := by
        apply sum_le_sum
        intro r _
        split_ifs
        · exact (Nat.mul_le_mul_left _ (hg r)).trans (by omega)
        · omega
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [T, pow_two, mul_comm]
  change Q ≤ (2*c)*T.card
  apply Nat.le_of_mul_le_mul_right (c:=Q) _ hQ
  nlinarith only [bound, mass]

/-- In a union of paths with step six, two adjacent directed edges give one three-term run. -/
theorem two_step_count (U : Finset ℕ) :
    let P := U.filter fun r => r+6 ∈ U
    let W := P.filter fun r => r+6 ∈ P
    2*P.card ≤ U.card + W.card := by
  let P := U.filter fun r => r+6 ∈ U
  let W := P.filter fun r => r+6 ∈ P
  let D := P.image fun r => r+6
  have hD : D ⊆ U := by
    rintro _ hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hr).2
  have cap := card_le_card (show P ∪ D ⊆ U from union_subset (filter_subset ..) hD)
  have dc : D.card = P.card := card_image_of_injective _ (fun _ _ eq => by omega)
  have inter : P ∩ D = W.image (fun r => r+6) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hp, hd⟩ := mem_inter.mp hx
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
      exact mem_image.mpr ⟨r,mem_filter.mpr ⟨hr,hp⟩,rfl⟩
    · intro hx
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
      obtain ⟨hrP,hr6⟩ := mem_filter.mp hr
      exact mem_inter.mpr ⟨hr6,mem_image.mpr ⟨r,hrP,rfl⟩⟩
  have wc : (P ∩ D).card = W.card := by
    rw [inter]
    exact card_image_of_injective _ (fun _ _ eq => by omega)
  have count := card_union_add_card_inter P D
  change 2*P.card ≤ U.card + W.card
  omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1_H1_R1.H1 := by
  intro density edges K hK
  let G (h : ℕ) := (range (2^(2*h)-12)).filter (fun n => 18≤n ∧ ∀ i<6,
    let x := n-i
    let Y := Nat.sqrt (2*2^(2*h))+1
    ∃ a b c : ℕ, a*b*c=x ∧ a^2≤2*x ∧ b^2≤2*x ∧ c^2≤2*x ∧
      K^2<a ∧ K^2<b ∧ K^2<c ∧ K*a<Y ∧ K*b<Y ∧ K*c<Y ∧ K*Y<a*b ∧ K*Y<b*c ∧ K*Y<c*a)
  let T (a h : ℕ) := (range (2^h)).filter (fun r =>
    2^h ≤ a * ((G h).filter (fun n => n % 2^h = r)).card)
  let B (h k : ℕ) := (range (2^(2*h))).filter (fun n => 18≤n ∧ ∀ i<6,
    let x := n-(6*k+i)
    let Y := Nat.sqrt (2*2^(2*h))+1
    ∃ a b c : ℕ, a*b*c=x ∧ a^2≤2*x ∧ b^2≤2*x ∧ c^2≤2*x ∧
      K^2<a ∧ K^2<b ∧ K^2<c ∧ K*a<Y ∧ K*b<Y ∧ K*c<Y ∧ K*Y<a*b ∧ K*Y<b*c ∧ K*Y<c*a)
  let F (h k r : ℕ) := ((B h k).filter (fun n => n%2^h=r)).card
  obtain ⟨c,hc,hcscales⟩ := density K hK
  let a := 2*c
  have ha : 0<a := by dsimp [a]; omega
  have sq (h : ℕ) : 2^(2*h) = (2^h : ℕ)^2 := by rw [Nat.mul_comm 2 h,pow_mul]
  have popular : ∀ L : ℕ, ∃ h ≥ L, 2^h ≤ a*(T a h).card := by
    intro L
    obtain ⟨h,hL,hm⟩ := hcscales L
    refine ⟨h,hL,popular_fibres (2^h) c (by positivity) (G h) ?_ hm⟩
    intro n hn
    have hn' := mem_range.mp (mem_filter.mp hn).1
    apply mem_range.mpr
    rw [← sq]
    omega
  obtain ⟨b,hb,hbscales⟩ := edges K hK a ha popular
  refine ⟨b*a^3+1,by omega,?_⟩
  intro L
  obtain ⟨h,hL,U,hU,links⟩ := hbscales L
  refine ⟨h,hL,?_⟩
  let Q := 2^h
  let P := U.filter fun r => r+6 ∈ U
  let W := P.filter fun r => r+6 ∈ P
  have paths := two_step_count U
  change 2*P.card ≤ U.card + W.card at paths
  change Q + b*U.card ≤ 2*b*P.card at links
  have many : Q ≤ b*W.card := by nlinarith only [links,Nat.mul_le_mul_left b paths]
  have tr (r k : ℕ) (hk : k ≤ 2) (hr : r+6*k<Q) :
      ((G h).filter fun n => n%Q=r).card ≤ F h k (r+6*k) := by
    apply card_le_card_of_injOn (fun n => n+6*k)
    · intro n hn
      obtain ⟨hG,hm⟩ := mem_filter.mp hn
      obtain ⟨hnrange,hn18,conditions⟩ := mem_filter.mp hG
      have hnsmall := mem_range.mp hnrange
      apply mem_filter.mpr
      constructor
      · apply mem_filter.mpr
        refine ⟨mem_range.mpr (show n+6*k < 2^(2*h) by omega),show 18 ≤ n+6*k by omega,?_⟩
        intro i hi
        simpa only [show n+6*k-(6*k+i)=n-i by omega] using conditions i hi
      · change (n+6*k)%Q=r+6*k
        rw [Nat.add_mod,hm,Nat.mod_eq_of_lt (show 6*k<Q by omega),Nat.mod_eq_of_lt hr]
    · intro n _ m _ eq
      exact Nat.add_right_cancel eq
  let score := fun r => F h 0 r*F h 1 r*F h 2 r
  have terminal (r) (hr : r ∈ W) : r+12 ∈ U := by
    obtain ⟨_,hr6⟩ := mem_filter.mp hr
    have last := (mem_filter.mp hr6).2
    simpa only [Nat.add_assoc] using last
  have total_bound (r) (hr : r ∈ W) : Q^3 ≤ a^3*score (r+12) := by
    obtain ⟨hrP,hr6P⟩ := mem_filter.mp hr
    have hr0 := hU (mem_filter.mp hrP).1
    have hr6 := hU (mem_filter.mp hr6P).1
    have hr12 := hU (terminal r hr)
    have bound := mem_range.mp (mem_filter.mp hr12).1
    change r+12<Q at bound
    have at0 := (mem_filter.mp hr12).2.trans
      (Nat.mul_le_mul_left a (tr (r+12) 0 (by decide) (by omega)))
    have at1 := (mem_filter.mp hr6).2.trans
      (Nat.mul_le_mul_left a (tr (r+6) 1 (by decide) (by omega)))
    have at2 := (mem_filter.mp hr0).2.trans
      (Nat.mul_le_mul_left a (tr r 2 (by decide) (by omega)))
    change Q ≤ a * F h 0 (r+12+6*0) at at0
    change Q ≤ a * F h 1 (r+6+6*1) at at1
    change Q ≤ a * F h 2 (r+6*2) at at2
    rw [show r+12+6*0=r+12 by omega] at at0
    rw [show r+6+6*1=r+12 by omega] at at1
    calc
      _ = Q*Q*Q := by ring
      _ ≤ (a*F h 0 (r+12))*(a*F h 1 (r+12))*(a*F h 2 (r+12)) :=
        Nat.mul_le_mul (Nat.mul_le_mul at0 at1) at2
      _ = _ := by dsimp [score]; ring
  have addin : Set.InjOn (fun r : ℕ => r+12) (↑W : Set ℕ) := fun _ _ _ _ eq => Nat.add_right_cancel eq
  have sub : (W.image fun r => r+12) ⊆ range Q := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp (hU (terminal r hr))).1
  have summed : W.card*Q^3 ≤ a^3*∑ r ∈ range Q, score r := by
    calc
      _ = ∑ _r ∈ W, Q^3 := by simp
      _ ≤ ∑ r ∈ W, a^3 * score (r+12) := sum_le_sum total_bound
      _ = a^3 * ∑ r ∈ W.image (fun r => r+12), score r := by
        rw [Finset.sum_image addin,Finset.mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset sub)
  have power : Q^4 ≤ b*a^3 * ∑ r ∈ range Q, score r := by
    calc
      _ = Q*Q^3 := by ring
      _ ≤ (b*W.card)*Q^3 := Nat.mul_le_mul_right _ many
      _ = b*(W.card*Q^3) := by ring
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left b summed
  have posQ : 0<Q := by dsimp [Q]; positivity
  have posScore : 0<∑ r ∈ range Q, score r := by
    by_contra! hz
    rw [show (∑ r ∈ range Q, score r) = 0 by omega, Nat.mul_zero] at power
    exact (by positivity : 0<Q^4).not_ge power
  have win : (2^(2*h) : ℕ)^2 < (b*a^3+1)*∑ r ∈ range Q, score r := by
    rw [sq]
    change (Q^2)^2 < _
    rw [← pow_mul]
    change Q^4 < _
    rw [Nat.add_mul,one_mul]
    omega
  change ((2:ℤ)^(2*h))^2 < ((b*a^3+1:ℕ):ℤ) * ∑ r ∈ range Q,
    (F h 0 r : ℤ)*(F h 1 r : ℤ)*(F h 2 r : ℤ)
  dsimp only [score] at win
  exact_mod_cast win

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1
