import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1


/-!
Specialize the polynomial and paired-node construction from pull request
38718 to the field of order 101. The 86 sample labels are distinct.
Eight hub polynomials leave 22 coefficients each after the private factors.
Eleven local equations per hub eliminate half the coefficients. An explicit
inverse of the remaining 88 by 88 minor certifies the normal-space test.
All finite identities are checked by the Lean kernel.
-/
namespace CriticalThreeQuotient

/-- A matrix with `r-b` rows has room in its kernel for a split injection
from `K^b`. The matrix `L` recovers the coordinates of that injection. -/
lemma kernel_frame {K : Type*} [Field K] {r b : ℕ} (hb : b ≤ r)
    (P : Matrix (Fin (r-b)) (Fin r) K) :
    ∃ Y : Matrix (Fin r) (Fin b) K, ∃ L : Matrix (Fin b) (Fin r) K,
      P * Y = 0 ∧ L * Y = 1 := by
  classical
  let F := P.mulVecLin
  have dims : Module.finrank K F.range + Module.finrank K F.ker = r := by
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using
      F.finrank_range_add_finrank_ker
  have room : Module.finrank K (Fin b → K) ≤ Module.finrank K F.ker := by
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    have height : Module.finrank K F.range ≤ r-b := by
      simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using F.range.finrank_le
    omega
  obtain ⟨g,hg⟩ := finrank_le_iff_exists_linearMap.mp room
  let f := F.ker.subtype.comp g
  have injective : Function.Injective f := Subtype.val_injective.comp hg
  obtain ⟨L,hL⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr injective)
  refine ⟨LinearMap.toMatrix' f,LinearMap.toMatrix' L,?_,?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',map_zero]
    change F.comp f = 0
    apply LinearMap.ext
    intro v
    exact (g v).property
  · rw [← LinearMap.toMatrix'_comp,hL,LinearMap.toMatrix'_id]

/-- Kernel frames for the two relation matrices faithfully represent every
rectangular matrix by left and right multiplication. -/
lemma kernel_frames {K : Type*} [Field K] {r b n : ℕ} (hb : b ≤ r) (hn : n ≤ r)
    (P : Matrix (Fin (r-b)) (Fin r) K) (Q : Matrix (Fin (r-n)) (Fin r) K) :
    ∃ Y : Matrix (Fin r) (Fin b) K, ∃ Z : Matrix (Fin r) (Fin n) K,
      P * Y = 0 ∧ Q * Z = 0 ∧
      Function.Injective (fun M : Matrix (Fin b) (Fin n) K => Y * M * Z.transpose) := by
  obtain ⟨Y,L,pY,left⟩ := kernel_frame hb P
  obtain ⟨Z,R,qZ,right⟩ := kernel_frame hn Q
  have recover (M : Matrix (Fin b) (Fin n) K) :
      L * (Y * M * Z.transpose) * R.transpose = M := by
    calc
      _ = (L * Y) * M * (R * Z).transpose := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
      _ = M := by rw [left,right,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
  refine ⟨Y,Z,pY,qZ,fun A B he => ?_⟩
  exact (recover A).symm.trans ((congrArg (fun C => L * C * R.transpose) he).trans (recover B))

end CriticalThreeQuotient

namespace CriticalThreeQuotient

/-- A commutator certificate specified only by its relation matrices yields
two kernel frames and a spanning tangent at the prescribed first-mode factors. -/
lemma tangent_of_kernel_commutators {K : Type*} [Field K] {b n r : ℕ}
    (hb : b ≤ r) (hn : n ≤ r) (l m : Fin r → K) (distinct : Function.Injective l)
    (P : Matrix (Fin (r-b)) (Fin r) K) (Q : Matrix (Fin (r-n)) (Fin r) K)
    (exactPair : ∀ E : Fin r → Fin r → K,
      (∀ u t, ∑ s, P u s*((l s-l t)*E s t) = 0) →
      (∀ u t, ∑ s, P u s*((m s-m t)*E s t) = 0) →
      (∀ v s, ∑ t, ((l s-l t)*E s t)*Q v t = 0) →
      (∀ v s, ∑ t, ((m s-m t)*E s t)*Q v t = 0) →
      ∀ s t, s≠t → E s t=0) :
    ∃ Y : Fin r → Fin b → K, ∃ Z : Fin r → Fin n → K,
      let x (s : Fin r) : Fin 3 → K := ![1,l s,m s]
      ∀ T : Fin 3 → Fin b → Fin n → K, ∃ u : Fin r → Fin 3 → K,
        ∃ v : Fin r → Fin b → K, ∃ w : Fin r → Fin n → K, ∀ i j k,
          T i j k=∑ t, (u t i*(Y t j*Z t k) + x t i*(v t j*Z t k) + x t i*(Y t j*w t k)) := by
  obtain ⟨Y,Z,pY,qZ,embed⟩ := kernel_frames hb hn P Q
  exact ⟨Y,Z,tangent_of_commutators l m distinct Y Z P Q pY qZ embed exactPair⟩

end CriticalThreeQuotient

namespace CriticalThreeCubic

/-- In a right-hand relation vanishing on the hub rows and their cubic
commutators, the four equations on a pair are equivalent to evaluation of
one scalar pole row. The coefficients do not depend on the sample column. -/
theorem right_pair_iff {I J K : Type*} [Fintype I] [Field K]
    (a p : I → K) (u v : K) (distinct : u≠v) (t : J → K) (S : I → J → K)
    (U V : J → K) (poles : ∀ j,t j+u+v≠0)
    (linear : ∀ j,U j+V j+∑ i,p i*S i j=0)
    (cubic : ∀ j,(u^2+u*t j+(t j)^2)*U j+(v^2+v*t j+(t j)^2)*V j+
      ∑ i,p i*(a i^2+a i*t j+(t j)^2)*S i j=0) :
    let C (s : K) (f : J → K) := fun j => (s^2+s*t j+(t j)^2)*f j
    let R := fun j => (∑ i,p i*(a i-u)*(a i-v)*S i j)/(t j+u+v)
    ∀ L : (J → K) →ₗ[K] K, (∀ i,L (S i)=0) → (∀ i,L (C (a i) (S i))=0) →
      ((L U=0 ∧ L V=0 ∧ L (C u U)=0 ∧ L (C v V)=0) ↔ L R=0) := by
  intro C R L hS hC
  have entries (j : J) := cubic_pair a p (fun i => S i j) u v (t j) (U j) (V j)
    (poles j) (linear j) (cubic j)
  have sumU : U+V+∑ i,p i • S i=0 := by
    funext j
    simpa only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using linear j
  have sumC : C u U+C v V+∑ i,p i • C (a i) (S i)=0 := by
    funext j
    simpa only [C,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mul_assoc] using cubic j
  have reduced : (u-v) • U=-(∑ i,(p i*(a i-v)) • S i)-R := by
    funext j
    simpa only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.neg_apply,Finset.sum_apply,R] using (entries j).1
  have reducedC : (u-v) • C u U=-(∑ i,(p i*(a i-v)) • C (a i) (S i))+
      (∑ i,(p i*(a i-u)*(a i-v)*(a i+(u+v))) • S i)+(u*v-(u+v)^2) • R := by
    funext j
    simpa only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.neg_apply,Finset.sum_apply,C,R] using (entries j).2
  have sumU' := congrArg L sumU
  have sumC' := congrArg L sumC
  have reduced' := congrArg L reduced
  have reducedC' := congrArg L reducedC
  simp only [map_add,map_sum,map_smul,smul_eq_mul,map_zero,hS,hC,mul_zero,Finset.sum_const_zero,
    add_zero] at sumU' sumC'
  simp only [map_add,map_sum,map_smul,map_neg,map_sub,smul_eq_mul,hS,hC,mul_zero,
    Finset.sum_const_zero,neg_zero,zero_sub,zero_add] at reduced' reducedC'
  constructor
  · rintro ⟨hu,_,_,_⟩
    rw [hu,mul_zero] at reduced'
    exact neg_eq_zero.mp reduced'.symm
  · intro h
    rw [h,neg_zero] at reduced'
    rw [h,mul_zero] at reducedC'
    have hu := (mul_eq_zero.mp reduced').resolve_left (sub_ne_zero.mpr distinct)
    have hcu := (mul_eq_zero.mp reducedC').resolve_left (sub_ne_zero.mpr distinct)
    exact ⟨hu,by simpa only [hu,zero_add] using sumU',hcu,by simpa only [hcu,zero_add] using sumC'⟩

end CriticalThreeCubic

namespace CriticalThreeCubic

/-- The two points of a pair and its hub coefficients form a matrix row
on the physical sample labels. -/
theorem pair_relation_matrix {K I J A : Type*} [Field K] [Fintype A] [Fintype I]
    (hub : I→A) (left right : J→A) (p : J→I→K) :
    ∃ P : Matrix J A K, ∀ j, ∀ f : A→K,
      (∑ s, P j s*f s)=f (left j)+f (right j)+∑ i,p j i*f (hub i) := by
  classical
  let P : Matrix J A K := fun j s =>
    (if s=left j then 1 else 0)+(if s=right j then 1 else 0)+
    ∑ i, if s=hub i then p j i else 0
  refine ⟨P,?_⟩
  intro j f
  simp only [P,add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,
    if_true,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

/-- If the diagonal entry in one row of a pair vanishes, eliminating the
other row gives its single weighted equation on the hub values. -/
theorem diagonal_row {K I : Type*} [Field K] [Fintype I] (a p S : I→K)
    (v t y : K) (lin : y+∑ i,p i*S i=0)
    (cub : (v^2+v*t+t^2)*y+∑ i,p i*(a i^2+a i*t+t^2)*S i=0) :
    (∑ i, p i*(a i-v)*(a i+v+t)*S i)=0 := by
  calc
    _=(∑ i, p i*(a i^2+a i*t+t^2)*S i)-(v^2+v*t+t^2)*(∑ i,p i*S i) := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _=0 := by linear_combination cub-(v^2+v*t+t^2)*lin

/-- Testing the two hub channels, one pole channel per pair, and the
physical diagonal equations suffices for injectivity of the two compressed
commutators, over any field. -/
theorem cubic_hub_kernel {K I J A V : Type*} [Field K] [Fintype I] [Fintype A]
    (t : A→K) (distinct : Function.Injective t) (hub : I→A) (left right : J→A)
    (cover : ∀ k, (∃ i,hub i=k) ∨ (∃ j,left j=k) ∨ ∃ j,right j=k)
    (separated : ∀ j,left j≠right j) (p : J→I→K) (Q : Matrix V A K)
    (poles : ∀ j k, t k+t (left j)+t (right j)≠0) (P : Matrix J A K)
    (row : ∀ j, ∀ f : A→K, (∑ s,P j s*f s)=f (left j)+f (right j)+∑ i,p j i*f (hub i)) :
    let a (i : I) := t (hub i)
    let u (j : J) := t (left j)
    let v (j : J) := t (right j)
    let R (j : J) (S : I→A→K) (k : A) := (∑ i,p j i*(a i-u j)*(a i-v j)*S i k)/(t k+u j+v j)
    (∀ S : I→A→K,
      (∀ i,S i (hub i)=0) →
      (∀ j,(∑ i,p j i*(a i-v j)*(a i+u j+v j)*S i (left j))=0) →
      (∀ j,(∑ i,p j i*(a i-u j)*(a i+u j+v j)*S i (right j))=0) →
      (∀ q i,(∑ k,S i k*Q q k)=0) →
      (∀ q i,(∑ k,(((t k)^2+a i*t k)*S i k)*Q q k)=0) →
      (∀ q j,(∑ k,R j S k*Q q k)=0) → S=0) →
    ∀ E : A→A→K,
      (∀ j k, (∑ s,P j s*((t s-t k)*E s k))=0) →
      (∀ j k, (∑ s,P j s*(((t s)^3-(t k)^3)*E s k))=0) →
      (∀ q s, (∑ k,((t s-t k)*E s k)*Q q k)=0) →
      (∀ q s, (∑ k,(((t s)^3-(t k)^3)*E s k)*Q q k)=0) →
      ∀ s k, s≠k → E s k=0 := by
  intro a u v R reduced E lB lC rB rC
  let B (s k : A) := (t s-t k)*E s k
  let C (s k : A) := ((t s)^2+t s*t k+(t k)^2)*B s k
  let S (i : I) := B (hub i)
  have diag (s : A) : B s s=0 := by simp [B]
  have factor (s k : A) : C s k=((t s)^3-(t k)^3)*E s k := by dsimp [C,B]; ring
  have lin (j : J) (k : A) : B (left j) k+B (right j) k+∑ i,p j i*S i k=0 :=
    (row j (fun s => B s k)).symm.trans (lB j k)
  have cub (j : J) (k : A) :
      ((u j)^2+u j*t k+(t k)^2)*B (left j) k+
      ((v j)^2+v j*t k+(t k)^2)*B (right j) k+
      ∑ i,p j i*((a i)^2+a i*t k+(t k)^2)*S i k=0 := by
    have z : (∑ s,P j s*C s k)=0 := by simp only [factor,lC j k]
    rw [row j] at z
    simpa only [C,S,u,v,a,mul_assoc] using z
  let L (q : V) : (A→K) →ₗ[K] K := ∑ k,(Q q k) • (LinearMap.proj k : (A→K) →ₗ[K] K)
  have readL (q : V) (f : A→K) : L q f=∑ k,f k*Q q k := by
    simp [L,LinearMap.sum_apply,mul_comm]
  have hB (q : V) (s : A) : L q (B s)=0 := (readL q _).trans (rB q s)
  have hC (q : V) (s : A) : L q (C s)=0 := by
    rw [readL]
    simp only [factor,rC q s]
  have allS : S=0 := by
    apply reduced
    · exact fun i => diag (hub i)
    · intro j
      have h := diagonal_row a (p j) (fun i => S i (left j)) (v j) (u j) (B (right j) (left j))
        (by simpa only [diag,zero_add] using lin j (left j))
        (by simpa only [diag,mul_zero,zero_add] using cub j (left j))
      simpa only [add_assoc,add_comm (v j) (u j)] using h
    · intro j
      exact diagonal_row a (p j) (fun i => S i (right j)) (u j) (v j) (B (left j) (right j))
        (by simpa only [diag,add_zero] using lin j (right j))
        (by simpa only [diag,mul_zero,add_zero] using cub j (right j))
    · exact fun q i => (readL q _).symm.trans (hB q (hub i))
    · intro q i
      have split : (fun k => ((t k)^2+a i*t k)*S i k)=C (hub i)-(a i)^2 • S i := by
        funext k
        change _=(((a i)^2+a i*t k+(t k)^2)*S i k)-(a i)^2*S i k
        ring
      rw [← readL,split,map_sub,map_smul,hC,hB q (hub i)]
      simp
    · intro q j
      have test := right_pair_iff a (p j) (u j) (v j) (distinct.ne (separated j)) t S
        (B (left j)) (B (right j)) (poles j) (lin j) (cub j) (L q)
        (fun i => hB q (hub i)) (fun i => hC q (hub i))
      apply (readL q _).symm.trans
      exact test.mp ⟨hB q _,hB q _,hC q _,hC q _⟩
  have s0 (i : I) (k : A) : S i k=0 := congrFun (congrFun allS i) k
  have pairZero (j : J) (k : A) : B (left j) k=0 ∧ B (right j) k=0 := by
    have h := (cubic_pair a (p j) (fun i => S i k) (u j) (v j) (t k)
      (B (left j) k) (B (right j) k) (poles j k) (lin j k) (cub j k)).1
    have hleft : B (left j) k=0 := by
      apply (mul_eq_zero.mp (show (u j-v j)*B (left j) k=0 by simpa only [s0,mul_zero,
        Finset.sum_const_zero,zero_div,neg_zero,sub_zero] using h)).resolve_left
      exact sub_ne_zero.mpr (distinct.ne (separated j))
    refine ⟨hleft,?_⟩
    simpa only [hleft,zero_add,s0,mul_zero,Finset.sum_const_zero,add_zero] using lin j k
  intro s k ne
  have zero : B s k=0 := by
    rcases cover s with ⟨i,rfl⟩ | ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact s0 i k
    · exact (pairZero j k).1
    · exact (pairZero j k).2
  exact (mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr (distinct.ne ne))

end CriticalThreeCubic

namespace CriticalThreeCubic

/-- A reduced hub test constructs actual second and third frames whose
three-slice tangent spans at the literal first factors (1,t,t³). The two
right-hand hub channels and one scalar pole per pair suffice. -/
theorem tangent_of_hub_injectivity {K I : Type*} [Field K] [Fintype I] {b n r : ℕ}
    (hb : b≤r) (hn : n≤r) (t : Fin r→K) (distinct : Function.Injective t)
    (hub : I→Fin r) (left right : Fin (r-b)→Fin r)
    (cover : ∀ k, (∃ i,hub i=k) ∨ (∃ j,left j=k) ∨ ∃ j,right j=k)
    (separated : ∀ j,left j≠right j) (p : Fin (r-b)→I→K) (Q : Matrix (Fin (r-n)) (Fin r) K)
    (poles : ∀ j k, t k+t (left j)+t (right j)≠0) :
    let a (i : I) := t (hub i)
    let u (j : Fin (r-b)) := t (left j)
    let v (j : Fin (r-b)) := t (right j)
    let R (j : Fin (r-b)) (S : I→Fin r→K) (k : Fin r) :=
      (∑ i,p j i*(a i-u j)*(a i-v j)*S i k)/(t k+u j+v j)
    (∀ S : I→Fin r→K,
      (∀ i,S i (hub i)=0) →
      (∀ j,(∑ i,p j i*(a i-v j)*(a i+u j+v j)*S i (left j))=0) →
      (∀ j,(∑ i,p j i*(a i-u j)*(a i+u j+v j)*S i (right j))=0) →
      (∀ q i,(∑ k,S i k*Q q k)=0) →
      (∀ q i,(∑ k,(((t k)^2+a i*t k)*S i k)*Q q k)=0) →
      (∀ q j,(∑ k,R j S k*Q q k)=0) → S=0) →
    ∃ Y : Fin r→Fin b→K, ∃ Z : Fin r→Fin n→K,
      let x (s : Fin r) : Fin 3→K := ![1,t s,(t s)^3]
      ∀ T : Fin 3→Fin b→Fin n→K, ∃ a' : Fin r→Fin 3→K,
        ∃ w' : Fin r→Fin b→K, ∃ z' : Fin r→Fin n→K, ∀ i j k,
          T i j k=∑ s,(a' s i*(Y s j*Z s k)+x s i*(w' s j*Z s k)+x s i*(Y s j*z' s k)) := by
  intro a u v R reduced
  obtain ⟨P,prow⟩ := pair_relation_matrix hub left right p
  exact CriticalThreeQuotient.tangent_of_kernel_commutators hb hn t (fun s => (t s)^3) distinct P Q
    (cubic_hub_kernel t distinct hub left right cover separated p Q poles P prow reduced)

end CriticalThreeCubic

namespace CriticalThreeCubic

/-- The pole coefficients can be prescribed directly when the physical
hubs are disjoint from the paired samples. The two diagonal tests then
use exactly the residues Gᵢ(aᵢ+u+v)/(aᵢ−u) and Gᵢ(aᵢ+u+v)/(aᵢ−v). -/
theorem tangent_of_hub_residues {K I : Type*} [Field K] [Fintype I] {b n r : ℕ}
    (hb : b≤r) (hn : n≤r) (t : Fin r→K) (distinct : Function.Injective t)
    (hub : I→Fin r) (left right : Fin (r-b)→Fin r)
    (cover : ∀ k, (∃ i,hub i=k) ∨ (∃ j,left j=k) ∨ ∃ j,right j=k)
    (separated : ∀ j,left j≠right j) (awayLeft : ∀ i j,hub i≠left j) (awayRight : ∀ i j,hub i≠right j)
    (G : Fin (r-b)→I→K) (Q : Matrix (Fin (r-n)) (Fin r) K)
    (poles : ∀ j k, t k+t (left j)+t (right j)≠0) :
    let a (i : I) := t (hub i)
    let u (j : Fin (r-b)) := t (left j)
    let v (j : Fin (r-b)) := t (right j)
    (∀ S : I→Fin r→K,
      (∀ i,S i (hub i)=0) →
      (∀ j,(∑ i,(G j i*(a i+u j+v j)/(a i-u j))*S i (left j))=0) →
      (∀ j,(∑ i,(G j i*(a i+u j+v j)/(a i-v j))*S i (right j))=0) →
      (∀ q i,(∑ k,S i k*Q q k)=0) →
      (∀ q i,(∑ k,(((t k)^2+a i*t k)*S i k)*Q q k)=0) →
      (∀ q j,(∑ k,((∑ i,G j i*S i k)/(t k+u j+v j))*Q q k)=0) → S=0) →
    ∃ Y : Fin r→Fin b→K, ∃ Z : Fin r→Fin n→K,
      let x (s : Fin r) : Fin 3→K := ![1,t s,(t s)^3]
      ∀ T : Fin 3→Fin b→Fin n→K, ∃ a' : Fin r→Fin 3→K,
        ∃ w' : Fin r→Fin b→K, ∃ z' : Fin r→Fin n→K, ∀ i j k,
          T i j k=∑ s,(a' s i*(Y s j*Z s k)+x s i*(w' s j*Z s k)+x s i*(Y s j*z' s k)) := by
  intro a u v reduced
  let p (j : Fin (r-b)) (i : I) := G j i/((a i-u j)*(a i-v j))
  have l (i : I) (j : Fin (r-b)) : a i-u j≠0 := sub_ne_zero.mpr (distinct.ne (awayLeft i j))
  have h (i : I) (j : Fin (r-b)) : a i-v j≠0 := sub_ne_zero.mpr (distinct.ne (awayRight i j))
  have gain (j : Fin (r-b)) (i : I) : p j i*(a i-u j)*(a i-v j)=G j i := by
    dsimp [p]
    field_simp [l i j,h i j]
  have lw (j : Fin (r-b)) (i : I) : p j i*(a i-v j)*(a i+u j+v j)=G j i*(a i+u j+v j)/(a i-u j) := by
    rw [← gain j i]
    field_simp [l i j]
  have rw' (j : Fin (r-b)) (i : I) : p j i*(a i-u j)*(a i+u j+v j)=G j i*(a i+u j+v j)/(a i-v j) := by
    rw [← gain j i]
    field_simp [h i j]
  apply tangent_of_hub_injectivity hb hn t distinct hub left right cover separated p Q poles
  intro S dH dU dV rH rC rR
  refine reduced S dH (fun j => ?_) (fun j => ?_) rH rC (fun q j => ?_)
  · simpa only [← lw] using dU j
  · simpa only [← rw'] using dV j
  · have z := rR q j
    change (∑ k,((∑ i,p j i*(a i-u j)*(a i-v j)*S i k)/(t k+u j+v j))*Q q k)=0 at z
    simpa only [gain] using z

end CriticalThreeCubic

namespace CriticalThreeCubic

open Polynomial

/-- If deg T≤q, then multiplication by T+w carries degree-<n polynomials
to degree below n+q. Its values on n+q distinct nodes therefore determine
the product itself. A pole row belongs to the evaluation code exactly when
its numerator has a bounded-degree polynomial quotient. -/
theorem pole_iff_divides {K : Type*} [Field K] {q n r : ℕ} (size : n+q≤r)
    (T f : K[X]) (w : K) (degreeT : T.natDegree≤q) (degreeF : f.natDegree<n)
    (z : Fin r → K) (distinct : Function.Injective z) (regular : ∀ i,T.eval (z i)+w≠0) :
    (∃ g : K[X], g.natDegree<n ∧ ∀ i,g.eval (z i)=f.eval (z i)/(T.eval (z i)+w)) ↔
      ∃ g : K[X], g.natDegree<n ∧ f=(T+C w)*g := by
  constructor
  · rintro ⟨g,dg,node⟩
    refine ⟨g,dg,eq_of_natDegree_lt_card_of_eval_eq _ _ distinct ?_ ?_⟩
    · intro i
      rw [eval_mul,eval_add,eval_C,node]
      field_simp [regular i]
    · have plus : (T+C w).natDegree≤q :=
        (natDegree_add_le ..).trans (max_le degreeT (by simp))
      have bound : ((T+C w)*g).natDegree≤(T+C w).natDegree+g.natDegree := natDegree_mul_le
      rw [Fintype.card_fin]
      omega
  · rintro ⟨g,dg,eq⟩
    refine ⟨g,dg,fun i => ?_⟩
    rw [eq,eval_mul,eval_add,eval_C]
    field_simp [regular i]

end CriticalThreeCubic

namespace CriticalThreeCubic

open Polynomial

/-- The top coefficient on a distinct finite evaluation grid is a
barycentric sum of the values. -/
theorem top_moment {K : Type*} [Field K] {r : ℕ} (z : Fin r → K) (distinct : Function.Injective z)
    (f : K[X]) (degree : f.natDegree<r) :
    (∑ i : Fin r, f.eval (z i)/(∏ j ∈ (Finset.univ : Finset (Fin r)).erase i, (z i - z j)))=f.coeff (r-1) := by
  classical
  by_cases zero : f=0
  · simp [zero]
  have deg : f.degree < ((Finset.univ : Finset (Fin r)).card : WithBot ℕ) := by
    rw [degree_eq_natDegree zero,Finset.card_univ,Fintype.card_fin]
    exact_mod_cast degree
  simpa only [Finset.card_univ,Fintype.card_fin] using (Lagrange.coeff_eq_sum distinct.injOn deg).symm

/-- The r−n barycentric moments are an exact parity check for evaluation
of degree-<n polynomials at r distinct points over any field. -/
theorem evaluation_iff_moments {K : Type*} [Field K] {r n : ℕ} (hn : 0<n) (enough : n≤r)
    (z : Fin r → K) (distinct : Function.Injective z) (v : Fin r → K) :
    (∃ f : K[X], f.natDegree<n ∧ ∀ i,f.eval (z i)=v i) ↔
      ∀ j : Fin (r-n), ∑ i : Fin r, (z i^j.val*v i)/(∏ k ∈ (Finset.univ : Finset (Fin r)).erase i, (z i - z k))=0 := by
  classical
  constructor
  · rintro ⟨f,df,valid⟩ j
    have bound : (X^j.val*f).natDegree≤j.val+f.natDegree := by
      simpa only [natDegree_X_pow] using
        (natDegree_mul_le : ((X^j.val : K[X])*f).natDegree≤(X^j.val : K[X]).natDegree+f.natDegree)
    have id := top_moment z distinct (X^j.val*f) (by omega)
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (X^j.val*f).natDegree < r-1)] at id
    simpa only [eval_mul,eval_pow,eval_X,valid] using id
  · intro vanishes
    let f := Lagrange.interpolate Finset.univ z v
    have valid (i : Fin r) : f.eval (z i)=v i :=
      Lagrange.eval_interpolate_at_node _ distinct.injOn (Finset.mem_univ i)
    refine ⟨f,?_,valid⟩
    by_cases zero : f=0
    · simpa only [zero,natDegree_zero] using hn
    have less : f.natDegree<r := by
      have h := Lagrange.degree_interpolate_lt v (s:=Finset.univ) distinct.injOn
      change f.degree < _ at h
      rw [degree_eq_natDegree zero,Finset.card_univ,Fintype.card_fin] at h
      exact_mod_cast h
    by_contra! large
    let j : Fin (r-n) := ⟨r-1-f.natDegree,by omega⟩
    have top : (X^j.val*f).natDegree=r-1 := by rw [natDegree_X_pow_mul _ zero]; dsimp [j]; omega
    have moment := top_moment z distinct (X^j.val*f) (by omega)
    have empty := vanishes j
    simp only [eval_mul,eval_pow,eval_X,valid] at moment
    rw [empty] at moment
    rw [←top,coeff_natDegree] at moment
    exact (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ X_ne_zero) zero)) moment.symm

end CriticalThreeCubic

namespace CriticalThreeCubic

open Polynomial

/-- Distinct scalar translates of one polynomial are comaximal, regardless
of how either translate factors over the field. -/
theorem coprime_private_poles {K : Type*} [Field K] (T : K[X]) {a b : K} (distinct : a≠b) :
    IsCoprime (T+C a) (T+C b) := by
  let v := C ((a-b)⁻¹)
  refine ⟨v,-v,?_⟩
  calc
    v*(T+C a)+(-v)*(T+C b) = v*C (a-b) := by rw [map_sub]; ring
    _ = 1 := by dsimp only [v]; rw [← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr distinct),map_one]

/-- The node factors and all assigned pole polynomials divide jointly. -/
theorem private_factor_dvd {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    (T : K[X]) (nodes : I → K) (poles : J → K)
    (node_inj : Function.Injective nodes) (pole_inj : Function.Injective poles)
    (disjoint : ∀ i j, T.eval (nodes i)+poles j≠0) (f : K[X])
    (roots : ∀ i, f.eval (nodes i)=0) (divs : ∀ j, T+C (poles j) ∣ f) :
    (∏ i, (X-C (nodes i)))*(∏ j, (T+C (poles j))) ∣ f := by
  have linear : (∏ i, (X-C (nodes i))) ∣ f := Fintype.prod_dvd_of_coprime
    (pairwise_coprime_X_sub_C node_inj) (fun i => dvd_iff_isRoot.mpr (roots i))
  have shifted : (∏ j, (T+C (poles j))) ∣ f := Fintype.prod_dvd_of_coprime
    (fun i j h => coprime_private_poles T (pole_inj.ne h)) divs
  have separate (i : I) (j : J) : IsCoprime (X-C (nodes i)) (T+C (poles j)) := by
    apply (prime_X_sub_C (nodes i)).coprime_iff_not_dvd.mpr
    intro h
    have bad := dvd_iff_isRoot.mp h
    change (T+C (poles j)).eval (nodes i)=0 at bad
    exact disjoint i j (by simpa only [eval_add,eval_C] using bad)
  exact (IsCoprime.prod_left (fun i _ => IsCoprime.prod_right (fun j _ => separate i j))).mul_dvd linear shifted

/-- With `T=X^q` of positive degree, the private product is monic of degree
`number of nodes + q * number of private poles`. -/
theorem private_factor_degree {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    {q : ℕ} (hq : 0<q) (nodes : I → K) (poles : J → K) :
    let H : K[X] := (∏ i, (X-C (nodes i)))*(∏ j, (X^q+C (poles j)))
    H.Monic ∧ H.natDegree=Fintype.card I+q*Fintype.card J := by
  intro H
  have a := monic_prod_X_sub_C nodes Finset.univ
  have b := monic_prod_of_monic Finset.univ (fun j => X^q+C (poles j)) (fun j _ => monic_X_pow_add_C (poles j) hq.ne')
  refine ⟨a.mul b,?_⟩
  dsimp only [H]
  rw [natDegree_mul a.ne_zero b.ne_zero,natDegree_finsetProd_X_sub_C_eq_card,
    natDegree_prod_of_monic _ _ (fun j _ => monic_X_pow_add_C (poles j) hq.ne')]
  simp [Nat.mul_comm]

/-- This quotient degree formula includes the zero polynomial, whose
quotient is zero and whose natural degree is zero. -/
theorem private_quotient_polynomial {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    {q : ℕ} (hq : 0<q) (nodes : I → K) (poles : J → K)
    (node_inj : Function.Injective nodes) (pole_inj : Function.Injective poles)
    (disjoint : ∀ i j, (nodes i)^q+poles j≠0) (f : K[X])
    (roots : ∀ i, f.eval (nodes i)=0) (divs : ∀ j, X^q+C (poles j) ∣ f) :
    let H : K[X] := (∏ i, (X-C (nodes i)))*(∏ j, (X^q+C (poles j)))
    ∃ Q : K[X], f=H*Q ∧ (Q=0 ↔ f=0) ∧ Q.natDegree=f.natDegree-(Fintype.card I+q*Fintype.card J) := by
  intro H
  obtain ⟨Q,repr⟩ := private_factor_dvd (X^q) nodes poles node_inj pole_inj
    (fun i j => by simpa only [eval_pow,eval_X] using disjoint i j) f roots divs
  change f=H*Q at repr
  obtain ⟨monic,degree⟩ := private_factor_degree hq nodes poles
  change H.Monic at monic
  change H.natDegree=Fintype.card I+q*Fintype.card J at degree
  have nonzero : H≠0 := monic.ne_zero
  have factors : Q=0 ↔ f=0 := by rw [repr]; simp [nonzero]
  refine ⟨Q,repr,factors,?_⟩
  by_cases zero : Q=0
  · simp only [zero,factors.mp zero,natDegree_zero,Nat.zero_sub]
  · have add := congrArg Polynomial.natDegree repr
    rw [natDegree_mul monic.ne_zero zero,degree] at add
    omega

/-- Evaluation uses exactly `d` quotient coefficients when the allowed
degree is less than the private-factor degree plus `d`. -/
theorem private_quotient {K : Type*} [Field K] {m g n d q : ℕ} (hq : 0<q) (hd : 0<d)
    (size : m+q*g+d=n) (nodes : Fin m → K) (poles : Fin g → K)
    (node_inj : Function.Injective nodes) (pole_inj : Function.Injective poles)
    (disjoint : ∀ i j, (nodes i)^q+poles j≠0) (f : K[X]) (deg : f.natDegree<n)
    (roots : ∀ i, f.eval (nodes i)=0) (divs : ∀ j, X^q+C (poles j) ∣ f) :
    ∃ a : Fin d → K, ∀ z : K, f.eval z = (∏ j, (z-nodes j))*(∏ j, (z^q+poles j)) *
      (∑ k, a k*z^k.val) := by
  obtain ⟨Q,repr,_,degree⟩ := private_quotient_polynomial hq nodes poles node_inj pole_inj disjoint f roots divs
  rw [Fintype.card_fin,Fintype.card_fin] at degree
  have short : Q.natDegree<d := by omega
  refine ⟨fun k => Q.coeff k.val,?_⟩
  intro z
  rw [repr,eval_mul,eval_mul,eval_prod,eval_prod]
  simp only [eval_sub,eval_add,eval_C,eval_X,eval_pow]
  rw [Q.eval_eq_sum_range' short z,← Fin.sum_univ_eq_sum_range]

end CriticalThreeCubic

namespace CriticalHigher.FourHub

def checkRange (test : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => checkRange test start n && test (start+n)

lemma checkRange_sound (test : ℕ → Bool) (start n : ℕ)
    (ok : checkRange test start n = true) (i : ℕ) (hi : start ≤ i) (lt : i < start+n) :
    test i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨front,back⟩ := Bool.and_eq_true_iff.mp ok
    by_cases h : i < start+n
    · exact ih front h
    · simpa only [show i=start+n by omega] using back

structure Prefix (test : ℕ → Bool) (n : ℕ) : Type where
  checked : ∀ i < n, test i = true

def Prefix.start (test : ℕ → Bool) : Prefix test 0 := ⟨fun _ h => by omega⟩

def Prefix.step {test : ℕ → Bool} {start len : ℕ} (p : Prefix test start)
    (ok : checkRange test start len = true) : Prefix test (start+len) := by
  refine ⟨fun i hi => ?_⟩
  by_cases h : i < start
  · exact p.checked i h
  · exact checkRange_sound test start len ok i (by omega) hi

def testFin {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (i : ℕ) : Bool :=
  if h : i < n then decide (P ⟨i,h⟩) else true

lemma Prefix.all {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (p : Prefix (testFin P) n) (i : Fin n) : P i := by
  simpa [testFin,i.isLt] using p.checked i.val i.isLt

end CriticalHigher.FourHub

namespace CriticalHigher.Hub101

/-- Consecutive 8-bit entries in a compact matrix row. -/
def digit (w j : ℕ) : ℕ := (w >>> (8*j)) % 256

def fromRows (n : ℕ) (A : ℕ → ℕ) : Matrix (Fin n) (Fin n) (ZMod 101) :=
  fun i j => digit (A i.val) j.val

private def radix : ℕ := 16777216

private def encode : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => f 0 + radix * encode n (fun j => f (j+1))

/-- Spread the 8-bit entries into 24-bit lanes before forming dot products. -/
def widen : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,w => w % 256 + radix * widen n (w >>> 8)

private lemma widen_spec (n w : ℕ) : widen n w = encode n (digit w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [widen,encode,ih]
    congr 2
    apply congrArg (encode n)
    funext j
    simp only [digit,show 8*(j+1)=8+8*j by omega,Nat.shiftRight_add]

private def sumUp : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => sumUp n f + f n

private lemma sumUp_spec (n : ℕ) (f : ℕ → ℕ) : sumUp n f = ∑ j : Fin n, f j.val := by
  induction n with
  | zero => simp [sumUp]
  | succ n ih => rw [sumUp,ih,Fin.sum_univ_castSucc]; rfl

private lemma encode_weighted {n : ℕ} (k : ℕ) (a : Fin n → ℕ) (f : Fin n → ℕ → ℕ) :
    (∑ j, a j * encode k (f j)) = encode k (fun i => ∑ j, a j * f j i) := by
  induction k generalizing f with
  | zero => simp [encode]
  | succ k ih =>
    simp only [encode,Nat.mul_add,Finset.sum_add_distrib]
    congr 1
    have term (j : Fin n) : a j * (radix * encode k (fun i => f j (i+1))) =
        radix * (a j * encode k (fun i => f j (i+1))) := by ring
    simp_rw [term]
    rw [←Finset.mul_sum,ih]

/-- Check every output lane against the requested row of the identity. -/
def checkDigits (row : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => true
  | n+1,offset,w =>
      (w % radix % 101 == (if row=offset then 1 else 0)) &&
        checkDigits row n (offset+1) (w / radix)

private lemma checkDigits_sound (row n offset : ℕ) (f : ℕ → ℕ)
    (small : ∀ j < n, f j < radix) (checked : checkDigits row n offset (encode n f) = true) :
    ∀ j < n, f j % 101 = if row=offset+j then 1 else 0 := by
  induction n generalizing offset f with
  | zero => omega
  | succ n ih =>
    have small0 := small 0 (Nat.succ_pos n)
    rw [checkDigits,encode,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small0,
      Nat.add_mul_div_left _ _ (by decide : 0 < radix),Nat.div_eq_of_lt small0,zero_add] at checked
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp checked
    intro j hj
    cases j with
    | zero => simpa using beq_iff_eq.mp head
    | succ j =>
      have h := ih (offset+1) (fun i => f (i+1)) (fun i hi => small _ (by omega)) tail j (by omega)
      simpa only [show offset+1+j=offset+(j+1) by omega] using h

/-- Verify a row of A times the candidate inverse, checking all integer dot
products simultaneously by carrying sufficiently wide lanes. -/
def rowOK (n : ℕ) (A B : ℕ → ℕ) (i : ℕ) : Bool :=
  let w := sumUp n (fun j => digit (A i) j * widen n (B j))
  checkDigits i n 0 w

private lemma row_sound {n : ℕ} (bound : n ≤ 256) (A B : ℕ → ℕ) (i : Fin n)
    (h : rowOK n A B i.val = true) (k : Fin n) :
    ((fromRows n A) * (fromRows n B)) i k = (1 : Matrix (Fin n) (Fin n) (ZMod 101)) i k := by
  let f (s : ℕ) := ∑ j : Fin n, digit (A i.val) j.val * digit (B j.val) s
  have w : sumUp n (fun j => digit (A i.val) j * widen n (B j)) = encode n f := by
    rw [sumUp_spec]
    simp_rw [widen_spec]
    exact encode_weighted n _ _
  have small (s : ℕ) (_hs : s < n) : f s < radix := by
    have le (j : Fin n) : digit (A i.val) j.val * digit (B j.val) s ≤ 65025 :=
      Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<256)))
        (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<256)))
    have total := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => le j)
    change (∑ j : Fin n, digit (A i.val) j.val * digit (B j.val) s) < radix
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
    apply lt_of_le_of_lt total
    change n*65025 < 16777216
    omega
  unfold rowOK at h
  rw [w] at h
  have hn := checkDigits_sound i.val n 0 f small h k.val k.isLt
  simp only [zero_add] at hn
  have hz := congrArg (fun t : ℕ => (t : ZMod 101)) hn
  simp only [ZMod.natCast_mod,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at hz
  simpa only [f,Nat.cast_sum,Nat.cast_mul,fromRows,Matrix.mul_apply,Matrix.one_apply,Fin.ext_iff] using hz

/-- One true row check per selected row supplies a right inverse over F₂₅₁. -/
theorem injective_of_rows {n : ℕ} (bound : n ≤ 256) (A B : ℕ → ℕ)
    (checks : ∀ i : Fin n, rowOK n A B i.val = true) :
    Function.Injective (fromRows n A).mulVec := by
  let _ : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  have prod : fromRows n A * fromRows n B = 1 :=
    Matrix.ext fun i k => row_sound bound A B i (checks i) k
  have det := congrArg Matrix.det prod
  rw [Matrix.det_mul,Matrix.det_one] at det
  have regular : (fromRows n A).det ≠ 0 := by
    intro h
    rw [h,zero_mul] at det
    exact (zero_ne_one : (0 : ZMod 101) ≠ 1) det
  exact Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr regular))

end CriticalHigher.Hub101

namespace CriticalHigher.Hub101

/-- The packed product can use a fast precomputed expansion whose equality
with the simple mathematical encoding is checked separately for each row. -/
def wideRowOK (n : ℕ) (A W : ℕ → ℕ) (i : ℕ) : Bool :=
  checkDigits i n 0 (sumUp n (fun j => digit (A i) j*W j))

theorem injective_of_wide {n : ℕ} (bound : n ≤ 256) (A B W : ℕ → ℕ)
    (prep : ∀ j : Fin n, W j.val = widen n (B j.val))
    (checks : ∀ i : Fin n, wideRowOK n A W i.val = true) :
    Function.Injective (fromRows n A).mulVec := by
  apply injective_of_rows bound A B
  intro i
  have eq : sumUp n (fun j => digit (A i.val) j*widen n (B j)) =
      sumUp n (fun j => digit (A i.val) j*W j) := by
    rw [sumUp_spec,sumUp_spec]
    exact Finset.sum_congr rfl fun j _ => congrArg (digit (A i.val) j.val * ·) (prep j).symm
  simpa only [rowOK,wideRowOK,eq] using checks i

end CriticalHigher.Hub101

namespace CriticalHigher.Hub101

def verifyRange (f : ℕ → Bool) (offset : ℕ) : ℕ → Bool
  | 0 => true
  | count+1 => verifyRange f offset count && f (offset+count)

theorem range_sound {f : ℕ → Bool} {off len : ℕ} (h : verifyRange f off len) :
    ∀ j, off ≤ j → j < off+len → f j=true := by
  induction len with
  | zero => omega
  | succ len ih =>
    obtain ⟨old,last⟩ := Bool.and_eq_true_iff.mp h
    intro j low high
    by_cases hj : j < off+len
    · exact ih old j low hj
    · have eq : j=off+len := by omega
      exact eq ▸ last

structure Prefix (f : ℕ → Bool) (last : ℕ) : Type where
  verified : ∀ j, j < last → f j=true

def startPrefix (f : ℕ → Bool) : Prefix f 0 := ⟨by intro j hj; omega⟩

def extendPrefix {f : ℕ → Bool} {off : ℕ} (p : Prefix f off) (len : ℕ)
    (h : verifyRange f off len = true) : Prefix f (off+len) := by
  refine ⟨fun j hj => ?_⟩
  by_cases earlier : j < off
  · exact p.verified j earlier
  · exact range_sound h j (by omega) hj

/-- Each lower half consists of g consecutive eight-bit entries. The next
upper half moves 16g positions to leave room for the twenty-four-bit lanes. -/
private def spreadAt (g w : ℕ) : ℕ :=
  let mask := ((1 <<< (8*g))-1) * (((1 <<< 6144)-1)/((1 <<< (48*g))-1))
  let keep := w &&& mask
  keep + ((w-keep) <<< (16*g))

def spread (w : ℕ) : ℕ :=
  spreadAt 1 (spreadAt 2 (spreadAt 4 (spreadAt 8 (spreadAt 16 (spreadAt 32 (spreadAt 64 (spreadAt 128 w)))))))

end CriticalHigher.Hub101

namespace CriticalHigher.PrivateBlocks

structure Data (K : Type*) (h b n r g m free : ℕ) where
  z : Fin r → K
  t : Fin r → K
  hub : Fin h → Fin r
  left : Fin (r-b) → Fin r
  right : Fin (r-b) → Fin r
  G : Fin (r-b) → Fin h → K
  owned : Fin h → Fin g → Fin (r-b)
  node : Fin h → Fin m → Fin r
  shared : Fin free → Fin (r-b)
  bary : Fin r → K
  weight : Fin h → Fin r → K

variable {K : Type*} [Field K] {h b n r g m free : ℕ} (D : Data K h b n r g m free)

def Data.a (i : Fin h) := D.t (D.hub i)
def Data.w (j : Fin (r-b)) := D.t (D.left j) + D.t (D.right j)
def Data.Q (v : Fin (r-n)) (s : Fin r) := D.z s^v.val * D.bary s
def Data.endAt (j : Fin (r-b)) (side : Fin 2) : Fin r := if side=0 then D.left j else D.right j
def Data.residue (j : Fin (r-b)) (i : Fin h) (s : Fin r) :=
  D.G j i * (D.a i+D.w j) / (D.a i-D.t s)

abbrev Channel (h q free : ℕ) := (Fin h × Fin q) ⊕ (Fin free × (Fin 2 ⊕ Fin q))

def Data.raw (ch : Channel h (r-n) free) (i : Fin h) (s : Fin r) : K :=
  match ch with
  | .inl (h,v) => if i=h then ((D.t s)^2+D.a h*D.t s)*D.Q v s else 0
  | .inr (j,.inl side) => if s=D.endAt (D.shared j) side then D.residue (D.shared j) i s else 0
  | .inr (j,.inr v) => (D.G (D.shared j) i / (D.t s+D.w (D.shared j))) * D.Q v s

def Data.coefficient (ch : Channel h (r-n) free) (i : Fin h) (k : ℕ) :=
  ∑ s, D.raw ch i s * (D.weight i s * D.z s ^ k)

lemma Data.zero_channel (S : Fin h → Fin r → K)
    (lef : ∀ j, ∑ i, D.residue j i (D.left j)*S i (D.left j) = 0)
    (rig : ∀ j, ∑ i, D.residue j i (D.right j)*S i (D.right j) = 0)
    (quad : ∀ v i, ∑ t, (((D.t t)^2+D.a i*D.t t)*S i t)*D.Q v t=0)
    (pole : ∀ v j, ∑ t, ((∑ i,D.G j i*S i t)/(D.t t+D.w j))*D.Q v t=0)
    (ch : Channel h (r-n) free) : ∑ i, ∑ t, D.raw ch i t * S i t = 0 := by
  classical
  rcases ch with ⟨i,v⟩ | ⟨j,side|v⟩
  · simp only [Data.raw,ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    simpa only [mul_right_comm] using quad v i
  · simp only [Data.raw,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    by_cases e : side=0
    · simpa [Data.endAt,e] using lef (D.shared j)
    · simpa [Data.endAt,e] using rig (D.shared j)
  · rw [Finset.sum_comm,← pole v (D.shared j)]
    apply Finset.sum_congr rfl
    intro t _
    simp only [Data.raw,Finset.sum_div,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring

end CriticalHigher.PrivateBlocks

namespace CriticalHigher.PrivateBlocks

variable {K : Type*} [Field K] {h b n r g m free : ℕ} (D : Data K h b n r g m free)

structure Moments (d : ℕ) where
  quad : Fin h → Fin (r-n+d) → K
  pole : Fin free → Fin h → Fin (r-n+d) → K

variable {d : ℕ} (M : Moments (h:=h) (K:=K) (n:=n) (r:=r) (free:=free) d)

structure Correct : Prop where
  quad : ∀ i e,M.quad i e = ∑ t,D.bary t * D.weight i t * ((D.t t)^2+D.a i*D.t t) * D.z t ^ e.val
  pole : ∀ j i e,M.pole j i e = ∑ t,D.bary t * D.weight i t / (D.t t + D.w (D.shared j)) * D.z t ^ e.val

def degreeIndex {q d : ℕ} (v : Fin q) (k : Fin d) : Fin (q+d) := ⟨v.val+k.val,by omega⟩

def short (ch : Channel h (r-n) free) (i : Fin h) (k : Fin d) : K :=
  match ch with
  | .inl (h,v) => if i=h then M.quad h (degreeIndex v k) else 0
  | .inr (j,.inl side) =>
    let s := D.endAt (D.shared j) side
    D.residue (D.shared j) i s * (D.weight i s * (D.z s)^k.val)
  | .inr (j,.inr v) => D.G (D.shared j) i * M.pole j i (degreeIndex v k)

lemma value_of_moments (valid : Correct D M) (ch : Channel h (r-n) free) (i : Fin h) (k : Fin d) :
    short D M ch i k = D.coefficient ch i k.val := by
  classical
  rcases ch with ⟨h,v⟩ | ⟨j,side|v⟩
  · by_cases e : i=h
    · subst h
      simp only [short,Data.coefficient,Data.raw,ite_true,valid.quad,degreeIndex,pow_add,Data.Q]
      apply Finset.sum_congr rfl
      intro t _
      ring
    · simp [short,Data.coefficient,Data.raw,e]
  · simp [short,Data.coefficient,Data.raw,ite_mul,Finset.sum_ite_eq']
  · simp only [short,Data.coefficient,Data.raw,valid.pole,degreeIndex,pow_add,Data.Q,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    ring

end CriticalHigher.PrivateBlocks

namespace CriticalHigher.PrivateBlocks

open Polynomial

variable {K : Type*} [Field K] {h b n r g m free : ℕ} (D : Data K h b n r g m free)

structure Good : Prop where
  distinctZ : Function.Injective D.z
  power : ∀ k,D.z k^(r-n) = D.t k
  distinctT : Function.Injective D.t
  cover : ∀ k,(∃ i,D.hub i=k) ∨ (∃ j,D.left j=k) ∨ ∃ j,D.right j=k
  separated : ∀ j,D.left j ≠ D.right j
  awayL : ∀ i j,D.hub i ≠ D.left j
  awayR : ∀ i j,D.hub i ≠ D.right j
  regular : ∀ j k,D.t k + D.w j ≠ 0
  individual : ∀ i j h,D.G (D.owned i j) h = if h=i then 1 else 0
  node_inj : ∀ i,Function.Injective (D.node i)
  pole_inj : ∀ i,Function.Injective (fun j => D.w (D.owned i j))
  position : ∀ i k,D.node i k = D.hub i ∨ ∃ j,
    D.node i k = D.left (D.owned i j) ∨ D.node i k = D.right (D.owned i j)
  bary : ∀ s,D.bary s = (∏ t ∈ (Finset.univ : Finset (Fin r)).erase s,(D.z s-D.z t))⁻¹
  weight : ∀ i s,D.weight i s =
    (∏ j : Fin m,(D.z s-D.z (D.node i j)))*(∏ j : Fin g,(D.t s+D.w (D.owned i j)))

lemma as_polynomial (ok : Good D) (positive : 0<n) (enough : n≤r) (S : Fin r → K)
    (rows : ∀ v, ∑ k,S k*D.Q v k = 0) :
    ∃ f : K[X], f.natDegree<n ∧ ∀ k,f.eval (D.z k)=S k := by
  apply (CriticalThreeCubic.evaluation_iff_moments positive enough D.z ok.distinctZ S).mpr
  intro v
  refine Eq.trans ?_ (rows v)
  apply Finset.sum_congr rfl
  intro k _
  rw [Data.Q,ok.bary]
  ring

lemma own_zero (ok : Good D) (i : Fin h) (j : Fin g) (s : Fin r)
    (different : D.hub i ≠ s) (S : Fin h → Fin r → K)
    (eqn : ∑ h,D.residue (D.owned i j) h s * S h s = 0) : S i s = 0 := by
  classical
  rw [Finset.sum_eq_single i] at eqn
  · have coeff : D.residue (D.owned i j) i s ≠ 0 := by
      simp only [Data.residue,ok.individual,ite_true,one_mul]
      exact div_ne_zero (ok.regular _ _) (sub_ne_zero.mpr (ok.distinctT.ne different))
    exact (mul_eq_zero.mp eqn).resolve_left coeff
  · intro h _ other
    simp [Data.residue,ok.individual,other]
  · simp

/-- Private pairs supply two physical roots and a complete degree-q pole
factor in each hub polynomial, compressing its evaluation vector to d scalars. -/
lemma expand_private {d : ℕ} (ok : Good D) (small : 0<r-n) (positive : 0<n)
    (enough : n≤r) (width : 0<d) (dimension : m+(r-n)*g+d=n)
    (S : Fin h → Fin r → K) (diag : ∀ i,S i (D.hub i)=0)
    (lef : ∀ j, ∑ h,D.residue j h (D.left j)*S h (D.left j)=0)
    (rig : ∀ j, ∑ h,D.residue j h (D.right j)*S h (D.right j)=0)
    (hubRows : ∀ v i,∑ k,S i k*D.Q v k=0)
    (poleRows : ∀ v j,∑ k,((∑ i,D.G j i*S i k)/(D.t k+D.w j))*D.Q v k=0)
    (i : Fin h) : ∃ c : Fin d → K, ∀ s,
      S i s = D.weight i s * (∑ k,c k * D.z s ^ k.val) := by
  classical
  obtain ⟨f,degree,values⟩ := as_polynomial D ok positive enough (S i) fun v => hubRows v i
  have roots (k : Fin m) : f.eval (D.z (D.node i k))=0 := by
    rw [values]
    rcases ok.position i k with loc | ⟨j,loc|loc⟩
    · simpa only [loc] using diag i
    · rw [loc]
      exact own_zero D ok i j _ (ok.awayL _ _) S (lef _)
    · rw [loc]
      exact own_zero D ok i j _ (ok.awayR _ _) S (rig _)
  have divs (j : Fin g) : X^(r-n)+C (D.w (D.owned i j)) ∣ f := by
    let F (s : Fin r) := S i s/(D.t s+D.w (D.owned i j))
    have one (s : Fin r) : (∑ h,D.G (D.owned i j) h*S h s)=S i s := by
      simp [ok.individual,ite_mul,Finset.sum_ite_eq']
    obtain ⟨q,dq,eval⟩ := as_polynomial D ok positive enough F
      (fun v => by simpa only [F,one] using poleRows v (D.owned i j))
    have hx (s : Fin r) : ((X^(r-n):K[X]).eval (D.z s)) = D.t s := by simp [ok.power]
    obtain ⟨Q,_,eq⟩ := (CriticalThreeCubic.pole_iff_divides (q:=r-n)
      (by omega : n+(r-n)≤r) (X^(r-n)) f (D.w (D.owned i j)) (by simp) degree D.z ok.distinctZ
      (fun s => by rw [hx]; exact ok.regular _ _)).mp
      ⟨q,dq,fun s => by rw [hx,values]; exact eval s⟩
    exact ⟨Q,eq⟩
  obtain ⟨c,e⟩ := CriticalThreeCubic.private_quotient small width dimension
    (fun k => D.z (D.node i k)) (fun j => D.w (D.owned i j))
    (ok.distinctZ.comp (ok.node_inj i)) (ok.pole_inj i)
    (fun s j => by rw [ok.power];exact ok.regular _ _) f degree roots divs
  exact ⟨c,fun s => by simpa only [values,ok.weight,ok.power] using e (D.z s)⟩

end CriticalHigher.PrivateBlocks
namespace CriticalHigher.PrivateBlocks

/-- Eliminate constraints supported on just one hub, using explicit
recovery identities followed by a single minor on the remaining columns. -/
theorem kill_of_recovery {K : Type*} [Field K] {h q d e : ℕ}
    (base : Fin h → Fin q → Fin d → K)
    (rest : Fin h → Fin e → Fin d)
    (R : Fin h → Fin d → Fin q → K) (P : Fin h → Fin d → Fin e → K)
    (identity : ∀ i k j, (if j=k then (1:K) else 0) =
      (∑ v,R i k v*base i v j) +
        ∑ l,P i k l*(if j=rest i l then 1 else 0))
    (measure : Fin (h*e) → Fin h → Fin d → K)
    (A : Matrix (Fin (h*e)) (Fin (h*e)) K)
    (entries : ∀ u i l,A u (finProdFinEquiv (i,l))=∑ k,measure u i k*P i k l)
    (inj : Function.Injective A.mulVec)
    (c : Fin h → Fin d → K)
    (local_zero : ∀ i v,∑ k,base i v k*c i k=0)
    (shared_zero : ∀ u,∑ i,∑ k,measure u i k*c i k=0) : c=0 := by
  classical
  have recover (i : Fin h) (k : Fin d) : c i k=∑ l,P i k l*c i (rest i l) := by
    have same : c i k = ∑ j,(if j=k then (1:K) else 0)*c i j := by
      simp [ite_mul,Finset.sum_ite_eq']
    calc
      _ = ∑ j, ((∑ v,R i k v*base i v j) +
          ∑ l,P i k l*(if j=rest i l then 1 else 0))*c i j := by
        rw [same]
        apply Finset.sum_congr rfl
        intro j _
        rw [identity i k j]
      _ = (∑ v,R i k v*(∑ j,base i v j*c i j)) +
          ∑ l,P i k l*c i (rest i l) := by
        simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul]
        congr 1
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro v _
          simp [Finset.mul_sum,mul_assoc]
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro l _
          simp [mul_ite,ite_mul,Finset.sum_ite_eq']
      _ = _ := by simp [local_zero]
  let x (u : Fin (h*e)) := c (finProdFinEquiv.symm u).1
    (rest (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2)
  have ker : A.mulVec x=0 := by
    funext u
    change (∑ v,A u v*x v)=0
    rw [← Equiv.sum_comp finProdFinEquiv (fun v => A u v*x v),Fintype.sum_prod_type]
    simp only [entries,x,Equiv.symm_apply_apply,Finset.sum_mul]
    rw [← shared_zero u]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [recover i k,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have zero := inj (ker.trans (Matrix.mulVec_zero A).symm)
  have rest0 (i : Fin h) (l : Fin e) : c i (rest i l)=0 := by
    simpa only [x,Equiv.symm_apply_apply,Pi.zero_apply] using congrFun zero (finProdFinEquiv (i,l))
  funext i k
  simpa only [rest0,mul_zero,Finset.sum_const_zero,Pi.zero_apply] using recover i k

end CriticalHigher.PrivateBlocks

namespace CriticalHigher.PrivateBlocks

variable {K : Type*} [Field K] {h b n r g m free d e : ℕ}
    (D : Data K h b n r g m free) (M : Moments (h:=h) (K:=K) (r:=r) (n:=n) (free:=free) d)

structure Recovery (h q d e : ℕ) (K : Type*) where
  rest : Fin h → Fin e → Fin d
  R : Fin h → Fin d → Fin q → K
  P : Fin h → Fin d → Fin e → K

variable (L : Recovery h (r-n) d e K)

def localIdentity : Prop := ∀ i k j, (if j=k then (1:K) else 0) =
  (∑ v,L.R i k v*M.quad i (degreeIndex v j)) + ∑ l,L.P i k l*(if j=L.rest i l then 1 else 0)

def smallEntry (ch : Channel h (r-n) free) (i : Fin h) (l : Fin e) : K :=
  ∑ k,short D M ch i k * L.P i k l

theorem tangent_of_small_minor (hb : b≤r) (hn : n≤r) (positive : 0<n)
    (small : 0<r-n) (width : 0<d) (dimension : m+(r-n)*g+d=n)
    (ok : Good D) (valid : Correct D M) (id : localIdentity M L)
    (sel : Fin (h*e) → Channel h (r-n) free) (A : Matrix (Fin (h*e)) (Fin (h*e)) K)
    (entries : ∀ u i l,A u (finProdFinEquiv (i,l))=smallEntry D M L (sel u) i l)
    (inj : Function.Injective A.mulVec) :
    ∃ Y : Fin r → Fin b → K, ∃ Z : Fin r → Fin n → K,
      let x (k : Fin r) : Fin 3 → K := ![1,D.t k,(D.t k)^3]
      ∀ F : Fin 3 → Fin b → Fin n → K, ∃ u : Fin r → Fin 3 → K,
        ∃ v : Fin r → Fin b → K, ∃ w : Fin r → Fin n → K, ∀ i j k,
          F i j k = ∑ s,(u s i*(Y s j*Z s k)+x s i*(v s j*Z s k)+x s i*(Y s j*w s k)) := by
  classical
  apply CriticalThreeCubic.tangent_of_hub_residues hb hn D.t ok.distinctT D.hub D.left D.right
    ok.cover ok.separated ok.awayL ok.awayR D.G D.Q (fun j k => by simpa [Data.w,add_assoc] using ok.regular j k)
  intro S dia eqL eqR hubRows quad pole
  have left : ∀ j,∑ h,D.residue j h (D.left j)*S h (D.left j)=0 := by simpa [Data.residue,Data.w,Data.a,add_assoc] using eqL
  have right : ∀ j,∑ h,D.residue j h (D.right j)*S h (D.right j)=0 := by simpa [Data.residue,Data.w,Data.a,add_assoc] using eqR
  have poles : ∀ v j,∑ k,((∑ i,D.G j i*S i k)/(D.t k+D.w j))*D.Q v k=0 := by simpa [Data.w,add_assoc] using pole
  choose c repr using expand_private D ok small positive hn width dimension S dia left right hubRows poles
  have row (ch : Channel h (r-n) free) : ∑ i,∑ k,short D M ch i k*c i k = 0 := by
    simp only [value_of_moments D M valid,Data.coefficient,Finset.sum_mul]
    rw [← D.zero_channel S left right quad poles ch]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [repr]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have qr (i : Fin h) (v : Fin (r-n)) : ∑ k, M.quad i (degreeIndex v k)*c i k=0 := by
    simpa only [short,ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true] using row (.inl (i,v))
  have zero := CriticalHigher.PrivateBlocks.kill_of_recovery (fun i v k => M.quad i (degreeIndex v k))
    L.rest L.R L.P id (fun u => short D M (sel u)) A entries inj c qr (fun u => row (sel u))
  funext i s
  simp [repr,zero]

end CriticalHigher.PrivateBlocks

namespace CriticalHigher.FrontierSeed.B47
open CriticalHigher.PrivateBlocks
open CriticalHigher.FourHub (Prefix testFin)
local instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩
private def byte (w i : ℕ) : ZMod 101 := ((w >>> (8*i)) % 256 : ℕ)
private def sharedRows : Array ℕ := #[0x34421e4f5b295e5e,0x2923164f594d3a60,0x415e5e584053471a,0x421d130a133a1530,0x460e290429364506,0x191a40034b12325f,0x252c3f314a1e1b53]
private def weights : Array ℕ := #[0x26260c072e192e1441240e120d291629482003555e0e442e1c2d0a130000262e5d1b3819512b1f28073e0d0e00004454444d0b55291f41422c423c3a00003b2407201a47213f03325660061300004846376122261b00,0x320231363b1228121329471964543d18013958016458544c606400003a475740223c2f4027263c345830000048113c44623331444a202940265900002b4e6110381e0b0e1f64114a140e00003b24441b4b231d4d000e,0x34351a4a231a4b5a614444143d3b46192459041b0f390b3500001b5f1c411e04212d16443a0314340000493206333e5c08303f5a2a361d190000471622354532103d3f132e061c0f00005162583a4757491b5600092f,0x5127340757234e5f062f431d3533092a13352c13515b00001d1359073106240a46381348611200001b2f5e5e1f5e08335b5d1053123b00002e2f42492d06083f36363839116100004a5a4d603b211562320100620f2c,0x393210573b3e0a0e17033910411c1a01232b405600006348454656352508584e52463e1b00000c362e1a1c27546042314624551300003c315e5620090d080f27382537110000040e212e083e4e0e532c470025284835,0x3d22114b5b3f344f634a423b201b3452601e00005d1416410d315b3050160a3b430d00004142160145071c244b625048280a00003215323d31255d5f365c064c5e6100000445034c5432211e1d52160a001e3c042939,0x41310506303d13284f64341f4e310356000039625a1a4562042c580805614b5500005f33414d0106410e5953102b1250000008625506351c1c415f0353154e2f00004e1a5d2d3d571c0a5219030b22003b45194e3829,0x3f4e1c4925434f17632048351e4f000021351f3a090e220e1f3a320b4c59000024345215623b590f5261370811210000033d292a455f5818110812183d5e00002b0207115048585f39043b034e1a0008634614180361]
private def quadMoments : Array ℕ := #[0x5758010a564c50001918015a2e48635c4c0e0a46601a0100000000000000000000,0x3e420e3743533f3c6142152c4b3950354c55072339010100000000000000000000,0x5d4546031e00580318470c313a345b400847164c25580100000000000000000000,0x3e064e1819625a454412140720073114131f36592f530100000000000000000000,0x50591f44623d0e343727110a402f2a39300e6028601b0100000000000000000000,0x601390725132f2617364f400b345b5c561c40322b5e0100000000000000000000,0x574003252b6326331f0e561d18266405600c450243280100000000000000000000,0xc425c5c600d4430261e513c2f5b4c065f413645292d0100000000000000000000]
private def poleMoments : Array ℕ := #[0x0,0x13d455b372b29555e5740392b5f24041b0e62050a0c111b3e201a185b1f53414e,0x864351b3b58333e333a0a342c5c181e434f644f4a4123545d375e523b2c3b4d45,0x252510330936255a1f18115959034f0830595032373c1717463b3409170f160457,0x48073346404b4d4757051c40604f330c212e070a53510c123b4f4e3f6160415548,0x571120470e095d1c4f1f610a3c06075b0831513b324b41572760243442481e1621,0x0,0x0,0x5021f31351c5f015a63245b612703602d0c6316041d1408175f0a0b4d04395d2b,0x5621602f461a4f601c18361e230a073e312c0a2d355e291f51574e030d510b600e,0x4457160f3515003f574c4c421c3947603b004c1c3232462d583c0a5400322d0101,0x0,0x306030002d50014e3e0026050a05000b2a632e4e00195b515b004f1104092e0033,0x1d063564003d3328393e4e2b59600200506415584e2e0f180a61002a023b1a2e09,0x4f3f36150e4e0c2c541a382c4c5e3b492e4d0d22315a0d320e543809304b210316,0x2a3d28313a3d330d1f0c1d115015035650644b274d2b432a3b5f1e2a023417300f,0x4b1551172c441711171e5b,0x0,0x4d1e60413f5b370e510b0a,0x0,0x10450e611b4f2557621b0d,0x0,0x11553304543217632d5328,0x0,0x1914382c585d530a1909631c535b152a58615c1c0216606109482b2a2c63604f3d,0x4549181330201802004c593105275e4e34274f00491f432e4c4d33224c2800053f,0x5a3f240c2c284f5b320056140e08461541280938004053300d26485d41025b0003,0x1b550910604c295e2b5c55064b021a3749364d20634b23544f1101050c3e341654,0x275b10474d03123f081d004c091a1b3e44040e0d550049021106193c39303b4b,0x0,0x503a064f1b253b0f2817081d45232806623a2541320d55311341232145625d383b,0x30f4736064b082504190f44251b0c23540d62391c253c62064613563b21506062,0x4b1551172c441711171e5b,0x0,0x4d1e60413f5b370e510b0a,0x0,0x10450e611b4f2557621b0d,0x0,0x11553304543217632d5328,0x0,0x47424a0f2d3d2227594403352d4e1848250e16011c1904482c635f27530f2a4128,0x0,0x19633e1523632d1c2e4c1828114f4a381148410d3d634007564e1d075f03292511,0x2140412d082512015f544d493e03482127312a335e02244f195f4916262f150954,0x0,0x0,0x0,0x393115335e6444382f006347264a15093b1c1d37001135514e4a4b364106580007,0x5d0d4f0e4b2e5d3d382f240963323c0418092d26560a354e46542e4a353f21500e,0xd40213064011819294300631d1a2f273e4a23110d004e5161565f062b312c6300,0x0,0x4b3662165c580a0d2a3117040f103330020e634f080c2e15531f2f173c4e325c25,0x1e262638232657153a06552a2121263121295a3d45124f1a1a21081a11192d2405,0x403b0d313d3b19434432201d1663082d16230d4b464151334e5c3f33316304625b,0x2b1c511e41615d441201632813492a5b37094b053e4e3843524f574d3504070659,0x0]
private def selected : Array ℕ := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]
private def restRows : Array ℕ := #[0x1514131211100f0e0d0c0b,0x1514131211100f0e0d0c0b,0x1514131211100f0e0d0c0b,0x1514131211100f0e0d0c0b,0x1514131211100f0e0d0c0b,0x1514131211100f0e0d0c0b,0x1514131211100f0e0d0c0b,0x1514131211100f0e0d0c0b]
private def recoverRows : Array ℕ := #[0x1000000000000000000014b0000000000000000014b4b00000000000000014b4b48000000000000014b4b480a0000000000014b4b480a2d00000000014b4b480a2d2c000000014b4b480a2d2c0a0000014b4b480a2d2c0a4800014b4b480a2d2c0a485b014b4b480a2d2c0a485b07,0x10000000000000000000164000000000000000001642d0000000000000001642d4e00000000000001642d4e0b000000000001642d4e0b330000000001642d4e0b331700000001642d4e0b33170d000001642d4e0b33170d450001642d4e0b33170d450e01642d4e0b33170d450e58,0x1000000000000000000010d0000000000000000010d1f00000000000000010d1f30000000000000010d1f30530000000000010d1f30531800000000010d1f3053183c000000010d1f3053183c390000010d1f3053183c395900010d1f3053183c395912010d1f3053183c39591246,0x10000000000000000000112000000000000000001124b0000000000000001124b0b00000000000001124b0b43000000000001124b0b43510000000001124b0b43514c00000001124b0b43514c21000001124b0b43514c214f0001124b0b43514c214f1001124b0b43514c214f104f,0x1000000000000000000014a0000000000000000014a1b00000000000000014a1b05000000000000014a1b054b0000000000014a1b054b0300000000014a1b054b0336000000014a1b054b03364f0000014a1b054b03364f2600014a1b054b03364f261b014a1b054b03364f261b58,0x100000000000000000001070000000000000000010706000000000000000107065f0000000000000107065f5e00000000000107065f5e27000000000107065f5e27060000000107065f5e27063700000107065f5e27063743000107065f5e270637431f0107065f5e270637431f09,0x1000000000000000000013d0000000000000000013d1200000000000000013d1227000000000000013d1227490000000000013d1227490700000000013d1227490736000000013d1227490736480000013d1227490736485b00013d1227490736485b5f013d1227490736485b5f36,0x100000000000000000001380000000000000000013841000000000000000138413f0000000000000138413f4c00000000000138413f4c3a000000000138413f4c3a360000000138413f4c3a361700000138413f4c3a361752000138413f4c3a361752100138413f4c3a361752103e]
private def basisRows : Array ℕ := #[0x10000000000000000000000010000000000000000000000010000000000000000000000010000000000000000000000010000000000000000000000010000000000000000000000010000000000000000000000010000000000000000000000010000000000000000000000010000000000000000000000010b371d020919575b1f054b1060084e4742562c5d024b130031392e1b1a2b2e40480328445c631c1d0d35020a64301b58512e5a1e14022d22322810595f162c0b2b2c641e0d1b084e55575f1d0a502c1121103827565e2c4849000b3c4b633a1a60325b361c0d5c471b2539132e074d231d1b362c1e44483642,0x1000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001391a2c153019105e422c64171f53174a1709171c162d60525c123e58246240594e2403500d195d17605f3e0b601353082462432f0e4a331c08292b2063050d50241723140a1324013f2e10520d2a465751253a074960534512124c153c2d331d52010e1b4f1c43570643362c5c585b5d0c3a31410039044e04,0x1000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001342b310a255d1e4f19400d3a054a4e57224f2f00311f484e09510d2937030e4130420f0655272143095c38530c642a1c1952633b4033180d22405007235f4c35553c04442d3a4e2011583d37395a1f21092e1a194c634959644f310e462946574f26120542341b4a1b4c4e20134617563e2d5c1306330a4414,0x10000000000000000000000010000000000000000000000010000000000000000000000010000000000000000000000010000000000000000000000010000000000000000000000010000000000000000000000010000000000000000000000010000000000000000000000010000000000000000000000015e455e345152462f0c361238172c14602a1d073d4b4b065003052355281363470b333a0346581c2f34325743011c5e352b1b484130205130234340311329291b4f4c0a2808503b13574e2c5b2106410b071a26061646084f5803114f2b280d533d5e1058515d293e2a313a49104f2d55213c4d4c1119616118,0x10000000000000000000000010000000000000000000000010000000000000000000000010000000000000000000000010000000000000000000000010000000000000000000000010000000000000000000000010000000000000000000000010000000000000000000000010000000000000000000000015b25363b2c3557053d054a33015e4d531b1b354b1b1b31282d473564353d54080555200725590f1e4e3f084b32202a5904184c01072203153c5d11133e535b53163647642f2f46350d3234324f0b41173e590f3a04152b262503612b1153592e64091b4a1a2f4a132208164d21585c621f5807250e2c250c51,0x1000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001255a310a090f4925333a074f3d1d12490d151d5b3506130d3459483e2f2920235f0e55165d23531c1b26585e605b2d351e1f4d484a24273347531f00093205290d060a563e2a555a2b46085637630b36062001413a2f43430a453e11031b2c13295f1f414949455e4044505515092c43093e311b0e62220154,0x1000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001000000000000000000000001484d3f016005592063223d40165217646251150b34124c242d642259543356112748314554061b19134a63490b25022916443c264b1f07492d4a0906395552180a362b5a0d1b2a4a0f604b2a481d2051554763126135635b2a4308472215110110105f2a555d0200045d1b0d0e36503b352e23443f03141f4c,0x100000000000000000000000100000000000000000000000100000000000000000000000100000000000000000000000100000000000000000000000100000000000000000000000100000000000000000000000100000000000000000000000100000000000000000000000100000000000000000000000129360a195f06242f203c385e2308615d1b022a153b4112454f110a4f2c1b01533f2c575d262b55184c172c4c3007274a575f5e3d54263a0e31524b1d1f3e5d631d36290154123632384b03061723471d35525b461a0346525f13533b42450d56184b1004324e4f403d273a5d4b3e0813400c0a204718164c0c]

def D : Data (ZMod 101) 8 47 75 86 4 9 7 where
  z t := byte 0x4135283f382d0d260e5722196323482e07270c592c3a44583064461749322540291d5b123b33085d562f4a1b360b4e4d47060a602a371409025c13315405424b3d5020510f621521535524015a2b5f4f1f041e183411 t.val
  t s := byte 0x415d264b4421141a0e574850495a634a333e432239386151086460520c12580d3c020a3b625323423009283d5c56132b1f065b16031b17311c34254c544f0b2e3f36454e35072f042a1e24010f2d5f10054d463a1911 s.val
  hub i := Fin.ofNat _ i.val
  left j := Fin.ofNat _ (8+2*j.val)
  right j := Fin.ofNat _ (9+2*j.val)
  G j i := if j.val<32 then (if j.val%8=i.val then 1 else 0) else byte sharedRows[j.val-32]! i.val
  owned i j := Fin.ofNat _ (8*j.val+i.val)
  node i j := if j.val=0 then Fin.ofNat _ i.val else
    Fin.ofNat _ (8+2*(8*((j.val-1)/2)+i.val)+(j.val-1)%2)
  shared j := Fin.ofNat _ (32+j.val)
  bary t := byte 0x161a27181f641455102c0c170203544a0120510a293724072e19351d481c0a0b1640386233452f0f3646226321642b1a12606362264613081601403b09340c14322615383c3e3d4e1064611150514d04534525274821 t.val
  weight i t := byte weights[i.val]! t.val

def M : Moments (K:=ZMod 101) (h:=8) (r:=86) (n:=75) (free:=7) 22 where
  quad i e := byte quadMoments[i.val]! e.val
  pole j i e := byte poleMoments[8*j.val+i.val]! e.val

def L : Recovery 8 11 22 11 (ZMod 101) where
  rest i l := Fin.ofNat _ ((restRows[i.val]! >>> (8*l.val))%256)
  R i k v := byte recoverRows[i.val]! (11*k.val+v.val)
  P i k l := byte basisRows[i.val]! (11*k.val+l.val)

def sel (u : Fin 88) : Channel 8 11 7 :=
  let z := selected[u.val]!
  let a := z%13
  .inr (Fin.ofNat _ (z/13),if a<2 then .inl (Fin.ofNat _ a) else .inr (Fin.ofNat _ (a-2)))

private abbrev baryP (s : Fin 86) : Prop := D.bary s = (∏ t ∈ (Finset.univ : Finset (Fin 86)).erase s,(D.z s-D.z t))⁻¹
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def baryOK : Prefix (testFin baryP) 86 := by
  let p : Prefix (testFin baryP) 0 := Prefix.start _
  iterate 21 let p := p.step (len:=4) (by decide +kernel)
  exact p.step (len:=2) (by decide +kernel)
private abbrev weightP (s : Fin 86) : Prop := ∀ i,D.weight i s = (∏ j : Fin 9,(D.z s-D.z (D.node i j)))*(∏ j : Fin 4,(D.t s+D.w (D.owned i j)))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def weightOK : Prefix (testFin weightP) 86 := by
  let p : Prefix (testFin weightP) 0 := Prefix.start _
  iterate 21 let p := p.step (len:=4) (by decide +kernel)
  exact p.step (len:=2) (by decide +kernel)
theorem geometry : Good D where
  distinctZ := by decide +kernel
  power := by decide +kernel
  distinctT := by decide +kernel
  cover := by decide +kernel
  separated := by decide +kernel
  awayL := by decide +kernel
  awayR := by decide +kernel
  regular := by decide +kernel
  individual := by decide +kernel
  node_inj := by decide +kernel
  pole_inj := by decide +kernel
  position := by decide +kernel
  bary := baryOK.all
  weight := fun i s => weightOK.all s i
private abbrev quadP (s : Fin 33) : Prop := ∀ i,M.quad i s = ∑ t,D.bary t*D.weight i t*((D.t t)^2+D.a i*D.t t)*D.z t^s.val
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def quadOK : Prefix (testFin quadP) 33 := by
  let p : Prefix (testFin quadP) 0 := Prefix.start _
  iterate 33 let p := p.step (len:=1) (by decide +kernel)
  exact p
private abbrev poleP (s : Fin 33) : Prop := ∀ j : Fin 7, ∀ i,M.pole j i s = ∑ t,D.bary t*D.weight i t/(D.t t+D.w (D.shared j))*D.z t^s.val
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def poleOK : Prefix (testFin poleP) 33 := by
  let p : Prefix (testFin poleP) 0 := Prefix.start _
  iterate 33 let p := p.step (len:=1) (by decide +kernel)
  exact p
theorem moments : Correct D M where
  quad := fun i e => quadOK.all e i
  pole := fun j i e => poleOK.all e j i
private abbrev recoverP (s : Fin 22) : Prop := ∀ i : Fin 8, ∀ j,(if j=s then (1:ZMod 101) else 0) = (∑ v,L.R i s v*M.quad i (degreeIndex v j)) + ∑ l,L.P i s l*(if j=L.rest i l then 1 else 0)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def recoverOK : Prefix (testFin recoverP) 22 := by
  let p : Prefix (testFin recoverP) 0 := Prefix.start _
  iterate 22 let p := p.step (len:=1) (by decide +kernel)
  exact p
private theorem recovery_identity : localIdentity M L := fun i k j => recoverOK.all k i j

open CriticalHigher.Hub101 (fromRows)
def matrixRows : Array ℕ := #[0x161f573b51163e224a1810305b435331024c223c2b525e1b622e252e3e18645605301b4e55271a1d5b082b0f311b4d495d523a613229270e1d2925120c093d485c2e076435090e54136049142b0e253d401d585c25223d1b,
  0x293b01240c0c604d2c6248071f47575e0b243d1438381d530f51204d3312540c0133205c302f490527401d5d50571b24061f5f1b5142223f45170e4125553a4b462e4361064514551e18602c4162060f403f14242c615f44,
  0x50410c32083a590f3e0d3a13514e431d10535e134a3422425003000e37075d3d385e4d281a1832162b5b4a3c540a3839164e005a4f4d3b0000000000000000000000,
  0xa160a63415b0a2310294f53374a13191434415e495f334e53630c525a30576220304a204b2f10132d530f151f120050091f31374c38160000000000000000000000,
  0x53640900443407562734623d004c435261185f3814350003453f1f002c19184212300b3360241f052251052a1f2c3c05314e5e530117470000000000000000000000,
  0x4d4a1c2d3f5811115254502c254e461d525418421430602d641915262b58110c0e5f071a4014432b2a011c4635204f3c5c12095f4d27150000000000000000000000,
  0x4656212548052f6033245f264d3614121f5c580241124d4c15444847002c272f1a4c0e503309171a020c124c135a2a29471843302241110000000000000000000000,
  0x4543a6250185d472503155e3964100a093e4a26515914095f49094c36351e2f4c5a534f1d15472d160b0e14442a572a1641355a0b64130000000000000000000000,
  0x5f541f2727461f3f5e3b0633122734324958573319634f5757382a0712142f16280f582d36160f5c47612736435d0e321d4d174019505a0000000000000000000000,
  0x2313403164052a4b3f124f5113543c3158573f1e03200b4a4d471a3d3b552c4a5c451a141d61480d5b4f53265a1657554d0630365952190000000000000000000000,
  0x12525a23264f1264380d294d500c3f572223392c4f190b323314026413011360211c24282449114c421c26375451476212290c415063450000000000000000000000,
  0x94e110010513b2e5c165b571000250e25502420030c344d61484e081013181d11541a5b4652364923422c415d344d390234420208201c0000000000000000000000,
  0xf4e3a4446041a323b2454283b240221553c144c5b0a62463a555c3344326333621c0819284f283836590c2149030917464e2320000b340000000000000000000000,
  0x351a101c0f074858100a0444241140384044121e383c2e6420514b63080c151a1536074b2f201d29314f45413604215d5062572920160c0c18313c2f302f3b3616073a5a621a494d3b4051262e2a49275b2b5d4c03395732,
  0x43626333a1a291545420c1009236245482c064b1d63273a25192e2d61071b2a1a1f6439593a42005715175d36493e18105c30564d1f2b491538451a5e231b182b35162f5e063149306146313f4f09000f32630446600a05,
  0x3c0f210c624749525e5a4503541c2d1916332c5c435f553619183840374f19623d474f3e17495c37231e06640000000000000000000000211a63615f5d260f0c532545602d133e5e150401124d610d5b213815082e311e30,
  0x26033c62254d60192051324e1e484c08092720323e5f0e23505c072e41360d3a35024d1e5a36343a0d43272d0000000000000000000000305b345b05560013180a35454f5542594e0263412b314e184e3a364d1d181d3d02,
  0x515637260b38300f0f0440501b3c371c231744222310185017172c025118352a3b3c33533b320f1c511f5a24000000000000000000000008575d0256464521182457521433444d545e1745532a594b5e055212003c3f121f,
  0x441328564e1f1132082749544c45381a1c0d251b1f57313a385856566427105e4f0f601f0a3b362c241a551400000000000000000000003e0a590c6054375f4b2b5931551b532b603e5a626061090b1e560e514815243428,
  0x5f1a1c53051250631340283e5a01535f443b2811220662130e2f2864423c070e59020e3632124f1554014b4000000000000000000000003b3c3f392e63494933585c0d063d0115495b1f01385a5c5e3662272f00000a5f0b,
  0x5a4a254210564957293635311e1b21111b4e32460d424c41070904241312375c483a584c52201e0b2d561d3b0000000000000000000000074c174a1b111f45325148413809412d0f60464b2e1710372d2f0d38312b46024d,
  0x1b4c0a2f30194e602e105a45013b3c4b0d47195a3532353d220b0221465b4b1c2b54430a334d05613a27313800000000000000000000003d4c2f63021a0452450308563f0f31592d383c48434b484c6441320b4450192a0f,
  0x1305a33521540314c454c514d3d48474c51494b421426552f3c5f29292d3e2c1a2d3e2b5c1715145659061d0000000000000000000000311747541a5135010a0a2f0b4717470b2b0f3623521f35035c64294e271f5e004f,
  0x1c2b381c56052c401f0f452364234c0a321e2938582d5452054d3f202e0938082b18070c25372d134025201f000000000000000000000050512d510d030b3931613b3452573022452d5a33632c442e51423a531546402c21,
  0x56410e4215013e6346032c38415c605d61510a272c111e63130052494c52565c0962084200023042055f0d42000000000000000000000018172c5f2f34285e075d212a2d313b4434185226002d2031094e445f1b3e566439,
  0x5f5b0c01014d4942490a280f223a5e181147642d1e5560484f4b3506450a305229340c274c0563223a08434a0000000000000000000000061b051d0949212a6304321f3e20563020133a4f3f1546304a635040350c22590a,
  0x14080d6319535f042e2a0c463a381e39065a440c162e2749005f395431075b1c2f380a1c3e130b0d1f3c3c3639476335052b451e52300a2058214d1d2b5d3c052d2b110c4a494228462f06311358081c295b3a0118522541,
  0x1a564a492f5f3552395a44081319334e442716245f251e07002f5f5d2c41070663572e4f6443122c2c154837263b2d152c3f1f2a48031a45033626420743522c483b5106381f3c1463255c0d1e634333473240612e4a3c49,
  0x406308625a0513215d22230000000000000000000000464949441e234016255416000000000000000000000018514b1b554e270e413d0d0000000000000000000000575e4b5807365460603b0f,
  0x4a2f04051e0c090b39484600000000000000000000003a302264035a49534b043c00000000000000000000000f2c5c61043f5109225a54000000000000000000000025512f3253200b3936371f,
  0x484f26511a0448463d3a500000000000000000000000623c57214a081753114e220000000000000000000000635f6256410806460630480000000000000000000000015e02482a5a06270e3452,
  0x1232393210351a32295d270000000000000000000000344161286112610c2e12360000000000000000000000481f1b1815200d1f3843400000000000000000000000181d56281545530400044d,
  0x264261075739594e263b39000000000000000000000007630663094f2f3d57420500000000000000000000003309081f1e304d225d491c0000000000000000000000212e0b513e100a171f3935,
  0x4f503e105416290c0d323100000000000000000000004d590001245e4d0f07080f0000000000000000000000563a3b620c37163d10162600000000000000000000005a52055c48470b605f4e1c,
  0x423a5a0d1f264162522757000000000000000000000050133e25186415031b156300000000000000000000005825152a591e43290317380000000000000000000000151d471f5415122e082250,
  0x4e50024d23422e3851021300000000000000000000004d0a2b270a4c5d185e1708000000000000000000000020501d2a46615a404b1c0d0000000000000000000000073a2e453659410a1e464e,
  0x204e256217222a10580a20000000000000000000000052206143402c2c3c364d5a00000000000000000000003143523f4b5f2a3649373800000000000000000000005a11234c53522502310062,
  0x171c144252461d345759420000000000000000000000360a5a064726135d532f2800000000000000000000002a325e5a405b6460294730000000000000000000000054514d14480f360a06045f,
  0x4b3138514d594e2f2c302e00000000000000000000003612104e3b511127511d13000000000000000000000026551330331b430e4e56370000000000000000000000404b5b1d3a3315580a3a1a,
  0x22b590e3a43292d3861345d2a1b59411d28420535280e40004206563d2b035543255b180f2621302c4e4027260c3d564d1c1d16534d5419102d230f014b1a510b3c185f515d575e431b35574c48421b5a532e56392a071a,
  0x5347282e05634b0c31330d07195b412d3f1e30271a515d48211614332d4853561f4e204323503f06340d28552752251d3702453f5f18515f3249023c2463554f3b40564e04494b090c1c105b210c276415343204562a4b45,
  0x4a535e6311591f0a1d220240372f0a50475651205138000000000000000000000016525a3d1027450e623257173d2f3053130f465f1e565e4f37640e403d314c1e025f0b214b302e2735590f0e0c1f046344420d010d5c1a,
  0x2e533401180416093a095343492a4531165c5255575800000000000000000000002362295a460c253d240a171f5215291c3c345b5a4d26583a1c26230d54564a413140183a4a41135b135a10453163070f2d6322205d284d,
  0x301414250409433c2e1807335a46074f623e115815230000000000000000000000500c47532d600f59143428393145150a433531030c15124a230d212f4510634f601244410c3f5301173953375a4c4c5d553b344f4d533f,
  0x262424023b496059475c4c09112b240d4f0c50160c3b000000000000000000000026052c4315505855603b2e572b6035393c4847104509564b5a2916174032084a472e2240081a18361411351c065c0d3a12374d19310d1e,
  0x1b502c4b25536060470a5c56520b0d4a354d621c0d550000000000000000000000621a3f4d290229322e4e04313f5752241d61230e5b25125f58015446273f18311013591f041263512f5022514a59044c33196063510745,
  0x594a542737252345596026543a4116090142051a4c2a00000000000000000000003c5f06472e601e32055c3223592b0f3d615a2b11212003312956274f1447385a262f422c10044a24416149136440254c182b1b63360415,
  0xc1e62100139031d5e355b2a45194c585f0d1603560e000000000000000000000061582521590d25413b2f15101a4a0057072e5153032e424d13520b63500a2c624054551d4a572a5163524d2956185610165d43180f3252,
  0x763330d472005202e2c5e5f2b2f003c02060520541b0000000000000000000000493d2f15622d5b325f055e143c452c5b333e2f272548385c294a173d3119006137183e1854170200585b6143013a48225e125d002e082b,
  0x3a1407300a281b1a0d1f0b482c5e1017404634240015000000000000000000000013564a221744561f444052493804092329452704042d57223a374f4c1a10064c3242380e1614222440301f39286127325b295b5a490203,
  0x492a1e3f07190745062c4214026427181a3601612d0c000000000000000000000002370f105a4e365f47152958195e4e612300220c13275b19363d392f38210d2d38175f420052525c572d6028322333523d19601a4c2b00,
  0x44032d16084b28402c592946163a115f07212a0a35180000000000000000000000333d094c26145b0f33083727230b44593a0a5960525a242a52160a334d1d173c37593038505d3f235f551d501a2f2639215a2621606063,
  0x4b0153141739444e2a5f063c213a1444074c0e17180a2e245c332a5e3959100b4f260f374e4f3d4e084235050b20563c0920515039414e45510b5907241b5a621e260413412c4827422a554e396444544409243c3b350341,
  0x364e45140c482059431905625003522c642261221d1b2c2f5b231258211e543b15274950471f1e10462e141830581c3f502321114d2e36264b2e3242592c611c4b0c512d5a1b1222210d0404582001184925063520375650,
  0x4a045506165b3f2310211f00000000000000000000005f3f3f3154623a012b0d0100000000000000000000001d3c4e143045553b07133e00000000000000000000005a2d5f62381c423d3d4413,
  0x36075d5b294d534f583a3e0000000000000000000000155e4b4e45323f5b085c43000000000000000000000038461b0c590d3c4a64213300000000000000000000005e2a49613a3658341c242e,
  0x3a2c1928315d3a3e50562a0000000000000000000000204352345653185b584d4b00000000000000000000000612092d074d535d533a570000000000000000000000082d1047210d30090b0c32,
  0x410158014560310113101700000000000000000000005551090b090a094a300a1e00000000000000000000005708141d26053e0822010a00000000000000000000005b1e5211432f3a2000200a,
  0x194608571c58182e19545800000000000000000000003c3725370564475a52030e0000000000000000000000314a4d080b3a486418541100000000000000000000003e41582a5c1b50532e3414,
  0x2c2a4e452239134d4b01030000000000000000000000361b00171429362a3c532a00000000000000000000002d1c19094125231335235800000000000000000000000d32281d473f583d351216,
  0x4656164b2719480626171c000000000000000000000016210c2b2f4e4f450f4f370000000000000000000000275b264c240b014f5c20220000000000000000000000431e3f2e42432b41404622,
  0x2e2a61301f46095a28613f0000000000000000000000361c50591c1f122f2918530000000000000000000000053f0e4c5d0c210a4e113e0000000000000000000000383c412f1c050f50263712,
  0x252e1b06372111451a51250000000000000000000000441d091a3a0202431e363200000000000000000000003701390d4e124c2854252200000000000000000000000d234e023a325e1059004d,
  0x372d3d46263e2b621c184600000000000000000000001e1c3225114221125b470b00000000000000000000004c3415210a1e030f4f5a3a0000000000000000000000422a0a3b47131c50302035,
  0x34035a2830182e070d050900000000000000000000001e0a414d2c2d58592d3d21000000000000000000000058302c3a3114013b452d250000000000000000000000075f151e3c044362503c06,
  0x491b4a57104b57001f071319140c125422054512335f422c4f184c1060554e115f47015e40335a550d5b4b0e1339022e292d2b242159285e53542057203d38172b422c1035421c523b234230462c093b4434395c074b3c42,
  0x27063c2723555a1723134b371928234a3e1a553347611e151a034948123341573639335410575b04013a1343365e3c4b2f111d0c1508340a4d4930641527102b152c3f4509162f0b3b4a17190b1e321260280e0639202811,
  0x3b3403490853205622260f00000000000000000000000000000000000000000000000000000000000000000043392a3b5038514e380b2a0155553b1743081508311d000000000000000000000027192907501e343e224b3e,
  0x6621005505a1505443d42000000000000000000000000000000000000000000000000000000000000000000082659081d316438005c39090d195e5a605a42020e3000000000000000000000002157221518193e23014230,
  0x422333320d482a5d6159140000000000000000000000000000000000000000000000000000000000000000000f600d094931231d3253440d620f241231311a150a2f0000000000000000000000213f3162295d3a13054344,
  0x17183d4b18125c040d2f5b0000000000000000000000000000000000000000000000000000000000000000002a0b370f0d082d502b2145010c3b2740212e2e4e05300000000000000000000000203300362e5156613c2b27,
  0x593f52362d5733135e150300000000000000000000000000000000000000000000000000000000000000000063620b5b5b3f4d5d6318005c232f1a1b1340044b3157000000000000000000000030532c182635183d464b28,
  0x3203360c47203b204f3c16000000000000000000000000000000000000000000000000000000000000000000252f0508272e0d244b3801320f2c1836435e3d4d1c2a00000000000000000000005b2217074d12625f255240,
  0x445f1d405062121453034e0000000000000000000000000000000000000000000000000000000000000000001c2c22221b4f020f0b23421152434b20045d153e073200000000000000000000001019163335313203255b4d,
  0x3b101611570f5c0b42290e0000000000000000000000000000000000000000000000000000000000000000001a460c623c422a435c4d0c485441345e51470855111e00000000000000000000000d4f43240216302b105a30,
  0x2217332423480d181c5912000000000000000000000000000000000000000000000000000000000000000000081106491f494a31414d541d5c5e3817530014063a3300000000000000000000001d540031562d0c3a644e00,
  0x2c3e23184719483d48171c000000000000000000000000000000000000000000000000000000000000000000473213250c285e40532913603224264c294946505a6200000000000000000000004c581954465819271c4d36,
  0x4a5e331a371f1a1f1c3e49000000000000000000000000000000000000000000000000000000000000000000271e1814166146161a5c58490b121562531e51393b20000000000000000000000011554660512e2b1902280b,
  0x2400f050a1e5827521207410b21250d11382317352c402c3905054849551e2c0f573317623548554b634a3123523b3e2b420a53223f4e22615f31135201450926325d1a0d503002425b5f5708283d41035948270b1b241d,
  0x64612121a11212763155d271c4e644639255d1a2a422c330a085b5c28424d50521c040a415f0b271d1a5523225704280d4c57240f53462b32492d5c2702404d0e1c550a571219064f25143e3625531061150c5a1f021656,
  0x3564165752240f301d4420275c523e3561391e20445d420531072d1e035c14002b054f511e0b5123041e57230000000000000000000000490b4256295206275f620253484d591e432e5e2d173d,
  0xb4e495c165b242e5c054f480f014d1c2747323533081a1d0c4f6420264e380f322847281f0b51525e0b1e3100000000000000000000003d186307515b0d5d465260061308444b61393613304c,
  0x1a5c432003263e51240158140b3f3513632b503442190d0c64010c18585816235c4a25003e0a4b5e5246541d0000000000000000000000353a591b241708331c4c2b1f494a031f155a57062c07,
  0x1245560f325547632c070c5b0c2d51515904040b1051614d02224f1055603211434445601501510d595d335000000000000000000000005c5e17400b29462d594f5c4145114b583b500555410a,
  0x5b265c123a5d0f4f275249611a523e32555e313c63390e5c63052f3007174f5d1552472f5a4b192e1f5b52140000000000000000000000541d26563d0d15094f0e374b1a27030527512235593c,
  0x4e61000e21152e603e5d03572715200516115a1a3c3534171542180d0a28002a44225503321e62420b084d210000000000000000000000572e081d172e631a0c40612005561f060b6411403d5f,
  0x274d264f58312e4b033d1e053700115d110f5a643d072815281a2e200b1a2504275033171b3b514006343d1500000000000000000000001506191b28195c114e4363102962023c0d2807016132,
  0x2a3b262d172d24642860515f442f34530f5327554f0e104627430f523a53095214620b1563084b253c145a5a00000000000000000000002f2f42521f5a550e4a3e26302d47552d285f46030963]


def inverseRows : Array ℕ := #[0x63480c28584b610a47112b00141c38085923524011343530311850025a193624192f350e210d19353a5532425f270a1506631d46190a1e050644480b2311133b5f263b431e47231e3b035441632d0b26391e3c1e641c2516,
  0x44135d4363335a4d59334101470c0e35623c072316401419173d240760231535515742344b061d421105025323034a05473c3f360041423d1b182151334425574c2c2103015e0506022a61341a1c05345c09414f23100807,
  0x48470f16303f375730235044242b001b4c521220170f1b30614608482d1e082e0126071b605d26000f46372b645e1c4b1e135b364f1f623c1c2b1a0619051e324238244f52490f4a282e58562f22291607493a1a4022062f,
  0x5d521d56583b5d2f504a272622562b203157333552051d223d2e1d3435272e40411f5b0b4f0a010f314f11462a452b2c070f621c3b0715040733205b4c3046480a433905232c0b2e3c2012082e25541a185d3d330f462b56,
  0x10105603235005373c4f0a1a25545e3764053f3321226323554f43240925314e222348432c124d410c372a0407401f31095b581f3d17525308480a01165a60135f025d29291c57315d334b215d084359145d034d51246020,
  0x403e4a1213471f575816560405260c5d5a282e270818452912000d3b611c2528513e2501241245041706401d4f01130d4c602b473c093c390b2e17611c3f580a371f180c0f2259241f4b090c3615523f4c580f4f04380547,
  0x4e601b0d3b2c040b3e44131b0e514129602f025f25162140120b182f09181922375a385b631c4e4e301f0c5b5103014222362a19393b5123605e045d023f362d0c5e353d2c3c61611e2f3839606452573a3f320c09490908,
  0x6311392751393500281a232539384e5942554d374f304d475862243146450637404621181927291b47640236383717112f481c5e03133213273759264859146254640c2355624f2b5c2b1827525a4954503f3d5423645212,
  0x4b2e074a36381e402a175e1a195c19012d28251028524f395e31442224642c2222503b1342364d300653435f4806123f25533d162d16513a4d4b0f162942490d2e3e0458214d2b070b02251b484a5f00343f0d5c0b325737,
  0x5f402f476220252a5b0336212d3055532e444a28083b1f4f0c4d583c2f10260a0617225a263016165e010407242e1116120b2f3e191c4f273b411c3a24046206621d575e15342615340b090d4a40395a050d112134441815,
  0x74a4e454a64503a23045e131c2213451b07315f5223143c2c3f0c2d13464f380f52521258495220313515421211263c5b34590c421f4f4d070f6352103e4d07055b3a0811625e3b2f1c511b434d0c006038572756563d2f,
  0x45455d24371a0d104d524a185224633030480506395f504a0a175e4b4d2b29110b01092c0a4532271f18421451215939142a3f4b221e4e01490f0c3b3b203c4e1743545940300b42030a080c0f1b031e2f6058422213451f,
  0x3a474d175a536425501f33570b3b5b361d2a195b0e4f555b440c245e1d63274d3b1e4637613d1962610f041a2f204646032f21231e12502c3537203c170d20453d45622c5e4c494d4a154b315c0c0a4f10456315123c432f,
  0x5c4031422e0e433c09170764635d415f0c305b48544e13350b36470564623664175c470d1263610d1706022954552851085f2c1a4522004a5d3e01460c5b505036100e5f473f285a2e00535e3222513c234a62614b462b5f,
  0x273b0f644a351d340718512c023e2e0f250d1708410f0e022109473828634e254a47474a282e0c3618051d3322340205122a2d5a1b5d015901451a601257115b5b04195e1c1d370d2c5a6330311263305b5464123c004427,
  0x5220323e3b4a081a095a33402f2c2854491a1a4d5d163341613e051a32123f03000758085e0022182046613a0326621a3a0c584e6017081a0551444e640d4c0c55001f4f5a47132634203c0b3c581e0a5858613035556403,
  0x12353d624e544a37622b1261244f38140625082b1046090d4804593910202c270c2405133d570f64245342451a065f0d5e003b174102303c3011645119395637195c4b5d4a300f3b52600e32140e630125360c175a5a2b50,
  0x5c300b3d08083527371e4808234948053d5d502d38490c3830500d2d31544e64443934062e3c244555604047211f066115413b5a0131592455135719313f1311082838530b5c551b0211001138022d403c5d1057142a4008,
  0x411a385126602957223c5563545c1237414e515a10564e25284e4c5b5d56023831374f043b32132f111c63011e190664442b013123040b46544e445f324f3b2721255b3e081d363c04235f05272a611b521a3e30583e002c,
  0x4b5c5c534634610a1250254c111c620858094e055b305d011a4a3d6252341b624f2b3f5e0147520c53284a1523500c02423044572d00195c61401325114b5a09553e3d27475a553d5f4a3815025e2009370e0502601143,
  0x60432e1b115c4532304a29463e2f5906603031542d3e2802033d1e4e0042554d165e11140c511a134e2b4037462317555e3f4a32274200450c1b2d0d164c410e33051c2a133e005e205b00150e200e4a54544e052f450722,
  0x2d1f27420d4a4024092c1d3f472b0e273b570238140b3f274e4a1d594f4b0e40631b274e4f1c1057176361135f16294f51200f431d2b1a601e013d5c351106085c080c2d0b21333650252f44144f27375502630e3148095a,
  0x1d63121240254f565018210b462e574c3a26485a5f5f350f1d3d402b3f040c456240104e210f091861083e210e5255471b064944505356160e214713341d2e45511d10293f603d40632914325c460021091a4c5101413a2b,
  0x4b5d4a5d475a610b3c13405f295864174255572d29572e271932135f5d2649560e070a0946144b615a4e1448616230632a1a041a164a2733601832542c553736271162611c162255264f64332b4f1307585734033817612f,
  0x631d0e160a1657070c594846092807106353100d121418451627244a2b1e4b3b25524a38244902150d42194837012f33131254213c1509271b1543612834443f31266459252a36255f26391a1d22182c62365d2640002841,
  0x4e625509506102032f610a0517073c58205a0d6212520a4a2622123f122823222d4629073825024f5d462d2956500d212108181d4c2b5e4e540a400b22275763135d0c00155426581f40535f1d3b4b282f3660312a3d2809,
  0x265f0e564513432a1b2e1e121b11545a3f434b5326253b4956312a6217320026020c2d5c0c3e41231f49351d5f1b000e2f401428262a3c5f26421261522939412d150f4d362c591d5f573d454536294761614a002c35044e,
  0x2f184356351f1728033a604b4020042c392e45085309035b2136621312593b6414140e22273c0107523f57346240422d0a271213030e1f080d420d2c2b2424385c153d2f430262556143034d155941014a3647032b0e592f,
  0x420c1b533d303b0a0d2b5457083834321b2b493037353f36362c223f3e63493f584c2e3331181839010f123717032931582c575b39044b3c37562702050a44475d38615a4460262f2e13091f1e2e5b285c1e3f201f1c0c38,
  0x3e0037192e4f3f0704331b12384b385f4b4c44195e1e1d4863571e11023e45645f262d5037261b34142f4031504d47600e0b26232f08144f612a154c31282a113703601a321b2825272f205c26393c10286053325f3f1e19,
  0x21564e14285c280416381707234a2a131564531a132802225a4a370c1a1953633248351626105c541f643d1d52325f0d165727115612231a2b6012450d095f5a3855345b13301537193a4c4e50262302440e5101311d3750,
  0x3910510401510d5e2d195550361c40214520312b551116483c445a2d0800000d174c6118221a194f3114421206140d3336095f1d091651600b4b162141400551262c0721271750233240491d1a431341102f033154255420,
  0x1d4e5e5f1f22410a4d2d1f1664350a6224066219272a1f3010592f11555253140103400f38573e035e03454e05481b4812280c0d0e3616252e533f3c225561074134244a3a1f62630a325c3557201548352c403a12460136,
  0x170800040132363f321233261904394f3b592a343e29205c1d173f1c450229646117172f372c413b3e430e4d43354d5d45431a430c2e35423d4c625100073b115b12614a0a0c3c0b42520a010a4347400309101f11390925,
  0x13501200164073c50184d09425a551b5b101e3f3861440e570f5064032e3f145a2b610732344112642b1460171d022e312120361847164d3b573b452a332031480e4b0138641716142e1c35303b303e3f374e4f2808162f,
  0x1d0b223c0f384a1f235d402a4b441c1c1530471e6324350a2b051332185a345801295b4b042d022a524a3c1e1602300f2513303a5810394113573b113d2a440e5b53384f031d3b0633153e454a0c274b2d48590e5204063f,
  0x845222739094f281e00414c292c0c22583f304e0e600e0801245c4323081b38060e620b341d2712381702270c15540e0e4f1d493a4044360c284d540f101129463f425b0115200909331d512008581b54294723554d0c3a,
  0x303e5203035b43320c2824582335175b15500548405d054745060855413b45583f0b0538372905245d0216263821151e2b2e4815375930371633162818383a1f5323624a0c492b5d5d394920323264045f0b5a4038632c01,
  0x470a2304334c0a093d5e092506491d6463165a201a5c4e2b3440244e4319382551375b27403a090c5b304201131c0b291a000d2c15202d232c38443e1a2a2c074f64545d11075d4f292522081f1e533011552c045743523f,
  0x3e0d2f55540d193059001c2e123d610d1908622c3119541f1d090e0b481b58263b0d0e4f2e225d3457254a153709033d3c223f075738244f27032315045c315d1732582a5c240f594143180e3b0262051a593c204b37574b,
  0xf364a07254f1f3556004e49221015071d126043551f563c204e185905591b533d0d286323304a2e25403920461247604c111030313f381d123a1e0048330035604a025502024d2942295a075f503d4558400233440d165b,
  0x625b1f482158574a1d10180e0d0c5700555f313b59194329523d18251f182e1856591d1a150d381b2b371c231e180c381f2f615d431c1b5154070033043c53531822361245644126135c005b081e4a2a632b622c0e3f2e43,
  0x4450e63135322482f0f5d230e29635b49623f005f272d5056222023391e50202217441750315d33394352352b0e2e0b2c36463b0764115337470a371a0b2f5b102a5c1732641e0361590d36391550624957114c092d3615,
  0x444f02331e5431633033303c152104112a2a13434209624462134b47073f561917413b212f1128020d310f55551516644f3435080c3c073813300d3e396159440b08204b2b2f4d0c5c040f3d035d42605d0e611b14433956,
  0x2b3e134e2d2c473007351428250b541309181b182f425f525c31055c4c363b2e3a3f565a1b034c432f5954022f270c0a6141615d26592b49165e34614d002850225f4e47513a354e32365d0f224b43022537261a3b47645e,
  0x34342d60041b2826412d34400c57455b351a3f100803020d282c082a122d3b322529540f4d5041294e2b1c555619564e5f5d5642062c1f00532b2c3e435e2502244b614c36503b39042e1045143024365b3f6118220d482a,
  0x2b415b341943454d222c11370e241c625b17171a10234119053b583e0157034746174728324718133f2744316319065c070d5e3629270b2e2c0f1c4a5033251c4d55142c56213f44495b0e403d0d2f2441443d1556534e48,
  0x483a351312361f2107072c0135523329534b2718572c0525105405144e09112a275e1b041c502b5b3060022f500e381b071c355f12101235345604230f24434f0a5b0e0729395a430a214a471757553415150124334e5646,
  0x3a2a3c192a3a4c51273e430326305c135c5c15161c5a47304032504c1c221007374d0b2d3e536110264b3d59614f440b41204e494a3258612d6423233d5f193946380c1105563600212801515a24403a291e272a234a1e5d,
  0xd5e3759192340443814402c344848485f2d2933390d326123143f2f56254664153a035e57040a2c285b1c03595f1f622e0d4a031f491854052b5c231b3d36623f0a484c091a3d0433473b002c29145c313741460b150148,
  0x62091a144a3f041933601f333307195e5b53295c5b314a3c1314135e1150241c4e5c5d2a270229235656533f2b0a11314d0d081e191f4245450c22094a34501c0c52551221543e0738074d3c3e334a0e45330254562d2a5a,
  0x210d5e15010437465d1d63525d610560251c271d0f0c20204d320a000c1c1251072e39215818254b0e320d5b00214e3712103629485f5724512727491a5a120c3b25520f011d31462760133a4c2c0022220810173a000f53,
  0x56620931083e3957170f5240261d595c5f2c294760033e045e59572d311a4a174a55522908486012331a3461354d0b6300622e533a2e57574a0e080846333e081b300c170834582b58522e326319581801454f06083a381a,
  0x48274406221d181b632f020913441553164e3f0b1439585f220333144a0c0905343d290f28072b4f071c4b3329303657373a24430f5615130f2937141a0b603045051f4f2d27284a0419124003304e116411280d2e381c2a,
  0x53465c32153014595d44412a1b445c22455f4c2d1e36363509431f5d171411203b44163d5d2a3b43201f394b196160336258445353034c1e2032053b5d143b3f30060b3f3d5f465638435800024f1251261d4d18103d5e27,
  0x230f3c2563172c2e45333d6405004c13060d3549371a021f3f3326631c34063c26340c23225733110c631f2a0c0e08321e2d1104361c301a3d0d1f4f583e521d445d1c632f26495662421f0b63200426035c2955355d332d,
  0x41543022173725200e5a16000a0645463c06060e3334630b5b612c221158281a0e0317472c091535604238192d5e431d182d3b360f150e1b3e48393c205b4f5c4f2f1b3e411018281f5b111d2c3c2f3f4961351a4404120f,
  0x353c203c274e4c4815305a58152f0a462b2439283e18043c3a10333d2f4a16524b29070c4f1e031a3f5a3506403c320859033e512b293f123c48053d2d0f23353e13522e1b1d1a592c133d4e545e1b5049054b1a39461a40,
  0x315662263042400d1f5a06344d3033562e2826005d4f465524480f22494c373a365515240260395c3c033305311b182937530f3b40612262552045142f0e40184d3d092257024105094d482c5f224d1f525253191e10415a,
  0x73b002634393833572d612b523d09102b59232d241216422f2d5f085f451c2f630d334750312622492309451d50383133444c162e39280a3b12380945392f2e23295e082a46493756210027414b23421d5f410648042600,
  0x5f0a022647290a441453292a393935284f0545183e3b6150553c4d335233161d1110421d4e225a4d5a0d42462843642f1313593861562d041e2e0862302f5e623503170e5a0b21371b4b281e040857281d5b154e2164234b,
  0x25282758510b635c5c492d612560385d2c5f073f58062819082e0a1f0461280a4a162f19342b37510c39413f564c29354b272f4600573b07184f1c215c3c36525702112212094a1a1419471a2a392947385d3b0c3a0f3922,
  0x5c3d2d250f1e4d0c165c081e3b460c634a25373d2c4d27214b1c0e02193b5c280714366262450e3e2422403130373b5d35163b4026060e090101574b070a3912622a0361164c495831390a14502d2a15370e47074e485e0f,
  0x3e2753284a1d0636400430115136180a3660596247473e5a4c1906201b0e634512491f146035555832525d1e3c3926184a1b542f3f5f325a22124d5253125130010f424f470a1a1364160a57602c26523e5011524d333137,
  0x4b142e0a353d1a2c3314154c24543c29374d5d2917460153181b445327344d31264b4e353f211f524d051e1f043f225717120729224b0c30583e52023f145834310728280a5e3a514f145d28063530351a5c3e2515176426,
  0x4e3d073e0d5e5d1a34162f28565c2a3409065d1522175f1107580632631d1315283f5a0a19635a0b2809556223313e2132560e5f5e64182c3e194e3b260a013a07055a34152e58305d1a2d4d20023546140a3526205c434a,
  0x17303a0a5157542c41384859190b18464a3c4f0027285a534c1f471b003907211a5f48643b28341d5e2450402d591d045c59632f131f2016335f1e1a02583a3f57462a4e05264639541349463b5909394e50224a2552413d,
  0x185102334f4112502f0d5224343c4f4e0862503127041f3e2c232b344b3d314047545d57362b120b2c1a381154314a3157134d0f294a0825642a224c610926370b321f32560e0524081007541133572e38562b58044b500c,
  0x36500c29493957382e214a58331e50562f631711493a000d2c2d410d2e1208414c4a4a5625004d5e48383d435600495f4a474b413d46493e4b2a22200752593f075435381a4e5c535303111d412c3a30125a3d5d10410f52,
  0x52093511165443495d282061224e4e342f01621004274354412e5b3f3f540604142d5560473010591b24133e3861514c4a5c21161e19601f125b5c560816510f2f1d623c3d61205b2e2f3740295c0d103b59114e054f2353,
  0x10f5a271b3f5c340a2f501d3554641420074d2202614e601e1c3f3d434034523e59480d2c45494c042f04281952642c323a0d4c0f573e1e1d02343923162a25595f1b210b581a015f404f144f1664033002112c0c5d5e30,
  0x475c2f3438182340544b3e4c4b520a64400a21124805404838104909214e442701471803395f1348572c563e2e19073062393f22443761523a341533530d4b1d522a575f4e28004d0709173116394358433b61611601094a,
  0x3542c033d5500494a17615414270d1848432d5f6319005e3c25101a20505d53451e196128134129370558352d55161506353c5a1c37150300212b3c35585a194355084a2c2162374538113e032b0d1f433932641c0c6341,
  0x10131f2919271a4046474416620661021635375f4d59160f4a4703575c332304564e48575e3911002c26321b3848334a1715202a223c121f414a224b5d2b1a493029190b0b10405f62465d0e02251d2625083c112e502f00,
  0x60150e2952430912451320422d2647231c030c49572405164c0b0a0a350b4b4d4b0952581024242a142003510c32564a12304b2e4e266356521d4440021e0939443c18272648492b5701430b5c2c1b103a5b3d55381c5a10,
  0x9486424290e350b040c1f1f62171021564c3e1e3f606220031f6347512c3e3a3f2a1a6043002901010a5c16383b314630384c1c504216393f3408422135611a0f352000302c0c120c5c3733365625591855263628055a58,
  0x30165244550d475d0b322b4708360d4c040335031a2a0b445c1a4f5d22320c40254932092429131c3e5b61143032601e3e4925370760004f590654310332351c30200f1b0b4f23473e32420444274c3554023006393d2b11,
  0x5e1e234d621a26453f0932280f3c09435b50416057491e291e25613f4e122701205e4056192f464952022a0348323233564b64204a0d4a424219191158375a2e42110d292448464217131f60282b10515f580d5247124707,
  0x52434a640e20390931584813215a5c1e6001382f3e17262d324334072f0f03425851400f475e202d3a001a254a0f184f23294d464a511c22310f044a3d1f051f45564f4c623d3b113356432b0f5759413f3a10025c2b614c,
  0x3e2f1b225352202509472d4440444924332127221f39134c3e5a1b4e25020a5d4a4d3f393e392d62040e4e4737335521585f2f2a636032242744541a5c383b0a1d17454a4b3654481e28355a5a494e4348461e591c4e1a59,
  0x315e543863511902312121223f435323271d5d392a14145d4640542b512d435e2e3e45321804025c0b64301b472a6164344763242f2506391132326063645f0b52022d0f0a0b413a62000b453a0d0225193138510f1c242b,
  0x15274a51111860465f55374e5b3d040c4f532c620f2a1b415a1e4a025c204b050758284e223b20501c0e241e33441e4b07424c31055d22352c1609002e013324122b56444d5a471506090f471e1a3a0a115e5539614e483c,
  0x4e0e5a1d30491b22355f11390b4b2513640814143a5a00480440515f4d11302948615e0442131a23233617610a51143e1a010501612441114f51113e2e4254635d1b4b2f0b35151e34594b344c5d22364117334b1463303e,
  0x5313090204182b31151c04135c1d142f3b243e263f290f244e5d43194b5b03405631502443600c37011d5d5b1100570e0542412b0050600f46015c4b4c620e1362100d3a574c09173e255e102a2633320234395714234f51,
  0x5a24392b4b1c040a3c3c2e3a56383935240c0c234a2c2a452f63023162542e621315175c2c01531740625c305a203130145c092a3f0e524f096450324314001f115b5a63010b3e431f1c5125411762295f191d3313150931,
  0x1b450c3d5c1a0f3631372c280111103d0d4e3845305e515e2c0d631a594101474f55443c52140800522a372648315d30181f3b051b5e2c0226473a4d39603c4b4655642a5e0e4d2c354d642710421b195c61480c5e456325,
  0x3932291a603a621d405c4b0047520f5a060a045e525e152123585e191b53630d160a496428423b2f2a3437421a2e0b11643b203d0017541e212c322506323e0543194f5a492c021a122e5a5a555c430a24213947290b322f,
  0x520038193b333f3428060e211220635a081a4b552663495c1a44304e1a4b530a2b194c41150f24493f2b4c452f4d4956260b073f2a3c1e3e23465e2b174e46551e481721465e0b092d033c063f2108383a632c124a022719]


private def packed (u : ℕ) := matrixRows[u]?.getD 0
private def inversePacked (u : ℕ) := inverseRows[u]?.getD 0
private def A : Matrix (Fin 88) (Fin 88) (ZMod 101) := fromRows 88 packed
private def wide (j : ℕ) := CriticalHigher.Hub101.spread (inversePacked j)
private def rowGood (i : ℕ) := (wide i == CriticalHigher.Hub101.widen 88 (inversePacked i)) &&
  CriticalHigher.Hub101.wideRowOK 88 packed wide i
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def checked : CriticalHigher.Hub101.Prefix rowGood 88 := by
  let p : CriticalHigher.Hub101.Prefix rowGood 0 := CriticalHigher.Hub101.startPrefix rowGood
  iterate 22 let p := CriticalHigher.Hub101.extendPrefix p 4 (by decide +kernel)
  exact p
private theorem injective : Function.Injective A.mulVec := by
  apply CriticalHigher.Hub101.injective_of_wide (by decide : 88≤256) packed inversePacked wide
  · intro i
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (checked.verified i.val i.isLt)).1
  · intro i
    exact (Bool.and_eq_true_iff.mp (checked.verified i.val i.isLt)).2
private abbrev entryP (s : Fin 88) : Prop := ∀ i : Fin 8, ∀ l,A s (finProdFinEquiv (i,l))=smallEntry D M L (sel s) i l
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def entryOK : Prefix (testFin entryP) 88 := by
  let p : Prefix (testFin entryP) 0 := Prefix.start _
  iterate 44 let p := p.step (len:=2) (by decide +kernel)
  exact p
private theorem read_entry (u : Fin 88) (i : Fin 8) (l : Fin 11) :
    A u (finProdFinEquiv (i,l))=smallEntry D M L (sel u) i l := entryOK.all u i l


private theorem fieldSpans :
    ∃ x : Fin 86 → Fin 3 → ZMod 101,
    ∃ y : Fin 86 → Fin 47 → ZMod 101,
    ∃ z : Fin 86 → Fin 75 → ZMod 101,
    ∀ T : Fin 3 → Fin 47 → Fin 75 → ZMod 101,
      ∃ u : Fin 86 → Fin 3 → ZMod 101,
      ∃ v : Fin 86 → Fin 47 → ZMod 101,
      ∃ w : Fin 86 → Fin 75 → ZMod 101, ∀ i j k,
        T i j k = ∑ a, (u a i * (y a j * z a k) + x a i * (v a j * z a k) +
          x a i * (y a j * w a k)) := by
  obtain ⟨Y,Z,f⟩ := tangent_of_small_minor D M L (by decide) (by decide) (by decide) (by decide)
    (by decide : 0 < 22) (by decide) geometry moments recovery_identity
    sel A read_entry injective
  exact ⟨fun i => ![1,D.t i,(D.t i)^3],Y,Z,f⟩

theorem tangent_iff_matrix {K A B C P : Type*} [Field K] [Fintype A] [Fintype B] [Fintype C]
    [Fintype P] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (x : P → A → K) (y : P → B → K) (z : P → C → K)
    (M : Matrix ((A × B) × C) (P × (A ⊕ (B ⊕ C))) K)
    (entry : ∀ i j k t s, M ((i,j),k) (t,s) =
      s.elim (fun i' => if i'=i then y t j*z t k else 0)
        (Sum.elim (fun j' => if j'=j then x t i*z t k else 0)
          (fun k' => if k'=k then x t i*y t j else 0))) :
    (∀ T : A → B → C → K, ∃ u : P → A → K, ∃ v : P → B → K, ∃ w : P → C → K,
      ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k))) ↔
    Function.Surjective M.mulVec := by
  have action (q : P × (A ⊕ (B ⊕ C)) → K) (i : A) (j : B) (k : C) :
      M.mulVec q ((i,j),k) = ∑ t, (q (t,.inl i)*(y t j*z t k) +
        x t i*(q (t,.inr (.inl j))*z t k) + x t i*(y t j*q (t,.inr (.inr k)))) := by
    change (∑ s, M ((i,j),k) s*q s)=_
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [entry,ite_mul,Finset.sum_ite_eq']
    ring
  constructor
  · intro spanning T
    obtain ⟨u,v,w,hit⟩ := spanning (fun i j k => T ((i,j),k))
    let q : P × (A ⊕ (B ⊕ C)) → K := fun (t,s) => s.elim (u t) (Sum.elim (v t) (w t))
    refine ⟨q,?_⟩
    funext ⟨⟨i,j⟩,k⟩
    exact (action q i j k).trans (hit i j k).symm
  · intro onto T
    obtain ⟨q,hit⟩ := onto (fun row => T row.1.1 row.1.2 row.2)
    refine ⟨fun t i => q (t,.inl i),fun t j => q (t,.inr (.inl j)),fun t k => q (t,.inr (.inr k)),?_⟩
    intro i j k
    exact (congrFun hit ((i,j),k)).symm.trans (action q i j k)


private theorem certificate : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1.H2 := by
  classical
  obtain ⟨x,y,z,spans⟩ := fieldSpans
  refine ⟨x,y,z,?_⟩
  intro H hx hy hz
  let M : Matrix ((Fin 3 × Fin 47) × Fin 75)
      (Fin 86 × (Fin 3 ⊕ (Fin 47 ⊕ Fin 75))) (ZMod 101) := fun ((i,j), k) (t,s) =>
    s.elim (fun i' => if i'=i then y t j*z t k else 0)
      (Sum.elim (fun j' => if j'=j then x t i*z t k else 0)
        (fun k' => if k'=k then x t i*y t j else 0))
  let E : (Fin 3 × Fin 47) × Fin 75 → ZMod 101 := fun ((i,j),k) => H i j k
  have hE : M.transpose.mulVec E = 0 := by
    apply (LastSliceDual.transpose_kernel_iff x y z M (by intros; rfl) E).mpr
    exact ⟨fun k t => by simpa [E,Fintype.sum_prod_type] using hz t k,
      fun t i => by simpa [E,Finset.mul_sum,mul_assoc] using hx t i,
      fun t j => by simpa [E,Finset.mul_sum,mul_assoc] using hy t j⟩
  have honto := (tangent_iff_matrix x y z M (by intros; rfl)).mp spans
  funext i j k
  obtain ⟨c,hc⟩ := honto (Pi.single ((i,j),k) (1 : ZMod 101))
  have hdot := Matrix.dotProduct_transpose_mulVec M c E
  rw [hE,hc,dotProduct_zero,dotProduct_single_one] at hdot
  exact hdot.symm

end CriticalHigher.FrontierSeed.B47

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1.H2 :=
  CriticalHigher.FrontierSeed.B47.certificate
