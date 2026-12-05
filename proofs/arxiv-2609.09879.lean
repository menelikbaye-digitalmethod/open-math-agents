import OMAStatements.S_arxiv_2609_09879
import Mathlib

open OMA.S_arxiv_2609_09879

namespace GradingObstruction

abbrev A := Matrix (Fin 2) (Fin 2) (ZMod 2)

def U : A := !![0,1;1,1]
def V : A := !![0,1;1,0]

def part (i : ZMod 2) (a : A) : Prop := a*U = (if i=0 then U else U^2)*a

instance (i : ZMod 2) (a : A) : Decidable (part i a) := inferInstanceAs (Decidable (_ = _))

def P (i : ZMod 2) : AddSubgroup A where
  carrier := {a | part i a}
  zero_mem' := by simp [part]
  add_mem' := by intro a b ha hb; change part i _; unfold part at *; rw [add_mul,mul_add,ha,hb]
  neg_mem' := by intro a ha; change part i _; unfold part at *; rw [neg_mul,mul_neg,ha]

def emb : ZMod 2 →+ ZMod 4 where
  toFun t := if t=0 then 0 else 2
  map_zero' := by decide
  map_add' := by decide

lemma emb_inj : Function.Injective emb := by decide

set_option maxRecDepth 10000 in
lemma decomposed (a : A) : ∃! f : ZMod 2 → A, (∀ i, part i (f i)) ∧ f 0 + f 1 = a := by
  have h : ∀ a : A, ∃ x y : A, part 0 x ∧ part 1 y ∧ x+y=a := by decide +kernel
  have un : ∀ x y : A, part 0 x → part 1 y → x+y=0 → x=0 ∧ y=0 := by decide +kernel
  obtain ⟨x,y,hx,hy,hs⟩ := h a
  let f : ZMod 2 → A := fun i => if i=0 then x else y
  have hf : (∀ i, part i (f i)) ∧ f 0 + f 1 = a := by
    refine ⟨?_,by simpa [f] using hs⟩
    intro i
    rcases (show ∀ j : ZMod 2, j=0 ∨ j=1 by decide) i with rfl | rfl
    · exact hx
    · exact hy
  refine ⟨f,hf,?_⟩
  rintro g ⟨hg,he⟩
  have h₀ : g 0-f 0 ∈ P 0 := (P 0).sub_mem (hg 0) (hf.1 0)
  have h₁ : g 1-f 1 ∈ P 1 := (P 1).sub_mem (hg 1) (hf.1 1)
  have hh : g 0-f 0 + (g 1-f 1) = 0 := by rw [sub_add_sub_comm, he, hf.2]; simp
  obtain ⟨h0,h1⟩ := un _ _ h₀ h₁ hh
  funext i
  fin_cases i
  · exact sub_eq_zero.mp h0
  · exact sub_eq_zero.mp h1

lemma strongP : Strong P where
  decompose a := by
    change ∃! f : ZMod 2 → A, (Function.support f).Finite ∧ (∀ i, part i (f i)) ∧ ∑ᶠ i, f i = a
    simpa only [Set.toFinite, true_and, finsum_eq_sum_of_fintype, show (Finset.univ : Finset (ZMod 2)) = {0,1} by decide,
      Finset.sum_pair (show (0:ZMod 2) ≠ 1 by decide)] using decomposed a
  one_mem := by change part 0 1; decide +kernel
  mul_mem := by
    exact (show ∀ i j : ZMod 2, ∀ a b : A, part i a → part j b → part (i+j) (a*b) by decide +kernel) _ _ _ _
  unit_sum i := by
    let w : A := if i=0 then 1 else V
    refine ⟨1,fun _ => w,fun _ => w,?_,?_⟩
    · intro k; change part i w ∧ part (-i) w
      exact (show ∀ j : ZMod 2, part j (if j=0 then (1:A) else V) ∧
        part (-j) (if j=0 then (1:A) else V) by decide +kernel) i
    · rw [Fin.sum_univ_one]
      fin_cases i <;> decide +kernel

lemma base_cases : ∀ t : A, part 0 t → t=0 ∨ t=1 ∨ t=U ∨ t=U^2 := by decide +kernel

lemma base_cube : ∀ t : A, part 0 t → t≠0 → t^3=1 := by decide +kernel

lemma odd_central : ∀ t : A, part 1 t → t*U=U*t → t=0 := by decide +kernel

lemma U_four : U^4 = U := by decide +kernel

lemma U_ne : U ≠ 0 ∧ U ≠ 1 := by decide +kernel

end GradingObstruction

open GradingObstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2609_09879.main) := by
  intro h
  obtain ⟨B,inst,Q,f,hinj,hQ,heq⟩ := h _ _ emb emb_inj A P strongP
  letI : Ring B := inst
  haveI : Nontrivial B := ⟨⟨f 0, f 1, fun he => zero_ne_one (hinj he)⟩⟩
  have hbase (x : B) (hx : x ∈ Q 0) : ∃ t : A, part 0 t ∧ f t = x := by
    have eq0 : (P 0).map f.toAddMonoidHom = Q 0 := by simpa using heq 0
    rwa [← eq0] at hx
  have hodd (x : B) (hx : x ∈ Q 2) : ∃ t : A, part 1 t ∧ f t = x := by
    have eq1 : (P 1).map f.toAddMonoidHom = Q 2 := heq 1
    rwa [← eq1] at hx
  have hcube (x : B) (hx : x ∈ Q 0) (hx0 : x≠0) : x^3=1 := by
    obtain ⟨t,ht,rfl⟩ := hbase x hx
    have htn : t≠0 := by rintro rfl; simp at hx0
    rw [← map_pow,base_cube t ht htn,map_one]
  obtain ⟨n,x,y,hxy,hsum⟩ := hQ.unit_sum (1:ZMod 4)
  have he : ∃ i, x i*y i ≠ 0 := by
    by_contra! hn
    simp [hn] at hsum
  obtain ⟨i,hi⟩ := he
  let w := x i
  let b := y i
  have hw : w ∈ Q 1 := (hxy i).1
  have hb : b ∈ Q 3 := (hxy i).2
  have hwbn : w*b ≠ 0 := hi
  have hwb : w*b ∈ Q 0 := hQ.mul_mem hw hb
  let v := b*((w*b)*(w*b))
  have hv : v ∈ Q 3 := hQ.mul_mem hb (hQ.mul_mem hwb hwb)
  have hwv : w*v = 1 := by
    dsimp only [v]
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using hcube (w*b) hwb hwbn
  have hvw0 : v*w ≠ 0 := by
    intro hz
    have h1 : (w*v)*(w*v) = w*(v*w)*v := by simp [mul_assoc]
    rw [hwv,hz] at h1
    simp at h1
  have hvw : v*w = 1 := by
    have hc := hcube (v*w) (hQ.mul_mem hv hw) hvw0
    have h2 : v*w*(v*w) = v*w := by calc
      _ = v*(w*v)*w := by simp [mul_assoc]
      _ = _ := by rw [hwv,mul_one]
    simpa only [pow_succ,pow_zero,one_mul,h2] using hc
  have hU : f U ∈ Q 0 := by
    have hh : U ∈ P 0 := by change part 0 U; decide +kernel
    rw [← show (P 0).map f.toAddMonoidHom = Q 0 by simpa using heq 0]
    exact ⟨U,hh,rfl⟩
  have hcon : w*f U*v ∈ Q 0 := hQ.mul_mem (hQ.mul_mem hw hU) hv
  obtain ⟨t,ht,het⟩ := hbase _ hcon
  have htw : f t*w = w*f U := by rw [het,mul_assoc, hvw,mul_one]
  have hvt : v*f t*w = f U := by rw [mul_assoc,htw,←mul_assoc,hvw,one_mul]
  have htu : t = U ∨ t = U^2 := by
    rcases base_cases t ht with rfl|rfl|h₁|h₂
    · simp at hvt
      exact False.elim (U_ne.1 (hinj (by simpa using hvt.symm)))
    · simp [hvw] at hvt
      exact False.elim (U_ne.2 (hinj (by simpa using hvt.symm)))
    · exact Or.inl h₁
    · exact Or.inr h₂
  have hc : w*w*f U = f U*(w*w) := by
    rcases htu with rfl|rfl
    · rw [mul_assoc,←htw,←mul_assoc,←htw,mul_assoc]
    · rw [map_pow] at htw
      have h4 : ((f U)^2)^2 = f U := by rw [← pow_mul]; exact (map_pow f U 4).symm.trans (congrArg f U_four)
      calc
        _ = w*((f U)^2*w) := by rw [mul_assoc,htw]
        _ = (w*f U)*f U*w := by simp [pow_two,mul_assoc]
        _ = ((f U)^2*(w*f U))*w := by
          exact congrArg (fun z : B => z*f U*w) htw.symm |>.trans (by simp [mul_assoc])
        _ = ((f U)^2)^2*(w*w) := by rw [←htw]; simp [pow_two,mul_assoc]
        _ = _ := by rw [h4]
  obtain ⟨s,hs,hes⟩ := hodd (w*w) (hQ.mul_mem hw hw)
  have hcomm : s*U = U*s := hinj (by simpa [map_mul,hes] using hc)
  have hs0 := odd_central s hs hcomm
  rw [hs0,map_zero] at hes
  have hnon : (w*w)*(v*v) = 1 := by calc
    _ = w*(w*v)*v := by simp [mul_assoc]
    _ = 1 := by rw [hwv,mul_one,hwv]
  rw [← hes,zero_mul] at hnon
  exact zero_ne_one hnon
