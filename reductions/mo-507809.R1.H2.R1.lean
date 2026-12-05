import OMAReductions.R_mo_507809_R1
import Mathlib

/-! A quantitative route to descent in Papanicolaou's two-branch graph.
Dolcruz's canonical predecessor has branch numerators 4, 2, 2 and common
denominator 3. Its total itinerary weight is exactly 8^k on any block of
3^k consecutive indices. H1 is its rigorous mean bound, proved below.
H2 only counts legal ancestors in a block lying entirely above the starting
index. A sufficiently populated block forces a smaller ancestor at time k.
-/
namespace OMA.R_mo_507809_R1_H2_R1
open Finset Function Filter

/-- Mean bound for the canonical predecessor, uniform in the initial offset. -/
def H1 : Prop :=
  let T := fun u : ℕ => if u%3=0 then 4*(u/3) else 2*(u/3)+u%3/2
  ∀ k b : ℕ, 3^k * (∑ i ∈ range (3^k), T^[k] (b+i)) ≤ (b+3^k)*8^k

/-- Find enough distinct ancestors inside a block starting at or above the
escaping index. No lower ancestor is assumed. -/
def H2 : Prop := by
  classical
  let T := fun u : ℕ => if u%3=0 then 4*(u/3) else 2*(u/3)+u%3/2
  let R := fun x y : ℕ => (3*x+1).divMaxPow 2=y ∨ (3*x+3).divMaxPow 2=y
  exact ∀ u : ℕ, 0<u → (∀ i, u≤T^[i] u) → Tendsto (fun i => T^[i] u) atTop atTop →
    ∃ k b : ℕ, 0<k ∧ u≤b ∧ (b+3^k)*8^k < (3^k*u)*
      ((range (3^k)).filter (fun i => Relation.ReflTransGen R (2*(b+i)+1) (2*u+1))).card

theorem mean_budget : H1 := by
  let T := fun u : ℕ => if u%3=0 then 4*(u/3) else 2*(u/3)+u%3/2
  let coeff (u : ℕ) := if u%3=0 then 4 else 2
  let weight : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ prev u => coeff u * prev (T u))
  have step_weight (j v : ℕ) : weight (j+1) v = coeff v * weight j (T v) := rfl
  have contraction (u : ℕ) : 3*T u ≤ coeff u*u := by
    unfold T coeff
    split <;> omega

  have iterate_weight_bound (N u : ℕ) : 3^N*T^[N] u ≤ weight N u*u := by
    induction N generalizing u with
    | zero => simp [weight]
    | succ n ih =>
      calc 3^(n+1)*T^[n+1] u = 3*(3^n*T^[n] (T u)) := by rw [Function.iterate_succ_apply,pow_succ]; ring
           _ ≤ 3*(weight n (T u)*T u) := Nat.mul_le_mul_left _ (ih _)
           _ = weight n (T u)*(3*T u) := by ring
           _ ≤ weight n (T u)*(coeff u*u) := Nat.mul_le_mul_left _ (contraction u)
           _ = weight (n+1) u*u := by simp only [weight]; ring

  have affine (x b : ℕ) : coeff (3*x+b)=coeff b ∧ T (3*x+b)=coeff b*x+T b := by
    have rem : (3*x+b)%3=b%3 := by omega
    have quot : (3*x+b)/3=x+b/3 := by rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide : 0<3), Nat.add_comm]
    constructor
    · unfold coeff
      rw [rem]
    · unfold T coeff
      rw [rem,quot]
      by_cases z : b%3=0
      · simp only [if_pos z]; ring
      · simp only [if_neg z]; ring

  have sum_triples (f : ℕ → ℕ) (m : ℕ) :
      (∑ i ∈ range (3*m), f i) = (∑ i ∈ range m, f (3*i)) +
        (∑ i ∈ range m, f (3*i+1)) + (∑ i ∈ range m, f (3*i+2)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ]
      change (∑ i ∈ range (((3*m+1)+1)+1), f i) = _
      simp only [sum_range_succ,ih]
      omega

  have coeff_sum {a : ℕ} (ha : a%3≠0) (b : ℕ) :
      coeff b+coeff (a+b)+coeff (2*a+b)=8 := by
    have ar : a%3=1 ∨ a%3=2 := by omega
    have br : b%3=0 ∨ b%3=1 ∨ b%3=2 := by omega
    have r1 : (a+b)%3=(a%3+b%3)%3 := Nat.add_mod _ _ _
    have r2 : (2*a+b)%3=(2*(a%3)+b%3)%3 := by simp [Nat.add_mod,Nat.mul_mod]
    rcases ar with h|h <;> rcases br with j|j|j <;> simp [coeff,r1,r2,h,j]

  have coeff_coprime {a : ℕ} (ha : a%3≠0) (b : ℕ) : (coeff b*a)%3≠0 := by
    unfold coeff
    split <;> omega

  /- The total multiplicative weight is exactly 8^N, also after translating or
  rescaling the progression by any multiplier coprime to 3. -/
  have total_weight (N a b : ℕ) (ha : a%3≠0) :
      (∑ i ∈ range (3^N), weight N (a*i+b))=8^N := by
    induction N generalizing a b with
    | zero => simp [weight]
    | succ n ih =>
      have block (r : ℕ) : (∑ i ∈ range (3^n), weight (n+1) (a*(3*i+r)+b)) = coeff (a*r+b)*8^n := by
        calc (∑ i ∈ range (3^n), weight (n+1) (a*(3*i+r)+b)) =
              ∑ i ∈ range (3^n), coeff (a*r+b)*weight n ((coeff (a*r+b)*a)*i+T (a*r+b)) := by
                apply sum_congr rfl
                intro i _
                have loc : a*(3*i+r)+b=3*(a*i)+(a*r+b) := by ring
                obtain ⟨wc,wt⟩ := affine (a*i) (a*r+b)
                rw [loc,step_weight,wc,wt,Nat.mul_assoc]
             _ = _ := by rw [←Finset.mul_sum,ih _ _ (coeff_coprime ha _)]
      rw [show 3^(n+1)=3*3^n by rw [pow_succ,Nat.mul_comm],sum_triples]
      have b0 := block 0
      simp only [Nat.add_zero,Nat.mul_zero] at b0
      rw [b0,block 1,block 2]
      have eqcoeff : coeff (0+b)+coeff (a*1+b)+coeff (a*2+b) = 8 := by
        have h0 := congrArg coeff (Nat.zero_add b)
        have h1 := congrArg (fun x => coeff (x+b)) (Nat.mul_one a)
        have h2 := congrArg (fun x => coeff (x+b)) (Nat.mul_comm a 2)
        exact (congrArg₂ Nat.add (congrArg₂ Nat.add h0 h1) h2).trans (coeff_sum ha b)
      rw [←Nat.add_mul,←Nat.add_mul,eqcoeff,pow_succ,Nat.mul_comm 8]

  intro k b
  change 3^k*(∑ i ∈ range (3^k), T^[k] (b+i)) ≤ _
  have total : (∑ i ∈ range (3^k), weight k (b+i))=8^k := by
    simpa only [Nat.one_mul,Nat.add_comm] using total_weight k 1 b (by decide)
  calc 3^k*(∑ i ∈ range (3^k), T^[k] (b+i)) = ∑ i ∈ range (3^k), 3^k*T^[k] (b+i) := Finset.mul_sum ..
       _ ≤ ∑ i ∈ range (3^k), weight k (b+i)*(b+3^k) := by
         apply sum_le_sum
         intro i hi
         exact (iterate_weight_bound k (b+i)).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (mem_range.mp hi).le _))
       _ = (b+3^k)*8^k := by rw [←Finset.sum_mul,total,Nat.mul_comm]

private theorem strip {z k u : ℕ} (eq : z=2^k*(2*u+1)) : z.divMaxPow 2=2*u+1 := by
  have odd : ¬2 ∣ 2*u+1 := by omega
  rw [eq,Nat.divMaxPow_base_pow_mul (by decide : 2≠0)]
  exact congrArg Prod.snd (Nat.maxPowDvdDiv_of_not_dvd odd)

theorem main : H1 → H2 → OMA.R_mo_507809_R1.H2 := by
  classical
  let T := fun u : ℕ => if u%3=0 then 4*(u/3) else 2*(u/3)+u%3/2
  let R := fun x y : ℕ => (3*x+1).divMaxPow 2=y ∨ (3*x+3).divMaxPow 2=y
  intro budget population u positive never escape
  obtain ⟨k,b,_,_,many⟩ := population u positive never escape
  let S := (range (3^k)).filter fun i => Relation.ReflTransGen R (2*(b+i)+1) (2*u+1)
  change (b+3^k)*8^k < (3^k*u)*S.card at many
  have back (z : ℕ) : R (2*T z+1) (2*z+1) := by
    by_cases z0 : z%3=0
    · left; apply strip (k:=2); simp [T,z0]; omega
    by_cases z1 : z%3=1
    · right; apply strip (k:=1); simp [T,z1]; omega
    · have z2 : z%3=2 := by omega
      left; apply strip (k:=1); simp [T,z2]; omega
  have back_many (z m : ℕ) : Relation.ReflTransGen R (2*T^[m] z+1) (2*z+1) := by
    induction m with
    | zero => exact Relation.ReflTransGen.refl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (Relation.ReflTransGen.single (back (T^[j] z))).trans ih
  by_contra no
  have lower (i : ℕ) (hi : i∈S) : u≤T^[k] (b+i) := by
    by_contra! drop
    exact no ⟨_,drop,(back_many _ _).trans (mem_filter.mp hi).2⟩
  have sum : u*S.card ≤ ∑ i ∈ range (3^k), T^[k] (b+i) := by
    calc u*S.card = ∑ _i ∈ S, u := by simp [Nat.mul_comm]
         _ ≤ ∑ i ∈ S, T^[k] (b+i) := sum_le_sum lower
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)
  have sum' : (3^k*u)*S.card ≤ 3^k*(∑ i ∈ range (3^k), T^[k] (b+i)) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ sum
  exact Nat.not_lt.mpr (sum'.trans (budget k b)) many

end OMA.R_mo_507809_R1_H2_R1
