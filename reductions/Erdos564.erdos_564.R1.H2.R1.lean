import OMAReductions.R_Erdos564_erdos_564_R1
import Mathlib

-- Credit: @smrivero
namespace OMA.R_Erdos564_erdos_564_R1_H2_R1
open Filter Finset Combinatorics

/-- A single exponential lower bound for the ordinary two-colour, three-uniform
Ramsey number. The known stronger lower bound of Erdős, Hajnal and Rado is
exponential in the square of n. -/
def H1 : Prop := ∀ᶠ n : ℕ in atTop, 2*(4^(30*n)+1) ≤ hypergraphRamsey 3 n

/-- The remaining colourings exhibit the same local obstruction in every large
region. At a pivot all pair links on 10n vertices have colour b, while n
vertex-disjoint base triples share a second colour c. Each is a 3-to-1
tetrahedron with that pivot, and the link condition also holds across petals. -/
def H2 : Prop := ∃ d : ℝ, 0<d ∧ ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, d*n≤k ∧ k≤n ∧
  ∀ f : Finset (Fin (hypergraphRamsey 3 n)) → Fin 3,
    (∀ U : Finset (Fin (hypergraphRamsey 3 n)),
      (4^(30*n)+1 ≤ U.card ∨ hypergraphRamsey 3 n ≤ 2*U.card) →
      ∃ v ∈ U, ∃ S ⊆ U.erase v, S.card=10*n ∧ ∃ b c : Fin 3, c≠b ∧
        (∀ x ∈ S, ∀ y ∈ S, x≠y → f (insert v {x,y})=b) ∧
        ∃ F : Finset (Finset (Fin (hypergraphRamsey 3 n))), F.card=n ∧
          (∀ e ∈ F, e⊆S ∧ e.card=3 ∧ f e=c) ∧
          ∀ e ∈ F, ∀ z ∈ F, e≠z → Disjoint e z) →
    ∃ T : Finset (Fin (hypergraphRamsey 3 n)), T.card=k ∧
      ∃ b : Fin 3, ∀ e : Finset (Fin (hypergraphRamsey 3 n)), e⊆T → e.card=3 → f e=b


theorem select_vertices {V : Type*} [DecidableEq V] (t : ℕ) (U : Finset V)
    (g : Finset V → Fin 3) (room : 4^t ≤ U.card) :
    ∃ A ⊆ U, A.card=t ∧ ∃ c : V → Fin 3,
      ∀ x ∈ A, ∀ y ∈ A, x≠y → c x=c y → g {x,y}=c x := by
  classical
  induction t generalizing U with
  | zero => exact ⟨∅,empty_subset _,rfl,fun _ => 0,by simp⟩
  | succ t ih =>
    have power : 0 < (4:ℕ)^t := pow_pos (by decide) _
    rw [pow_succ] at room
    obtain ⟨v,mv⟩ := Finset.card_pos.mp (show 0<U.card by omega)
    let R := U.erase v
    let q := fun w => g {v,w}
    have count : R.card+1=U.card := card_erase_add_one mv
    have enough : (univ : Finset (Fin 3)).card*4^t ≤ R.card := by simp; omega
    obtain ⟨b,_,big⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (fun w (_ : w∈R) => mem_univ (q w)) univ_nonempty enough
    obtain ⟨A,sub,card,c,edges⟩ := ih (R.filter fun w => q w=b) big
    have memA {w} (hw : w∈A) : w≠v ∧ w∈U ∧ g {v,w}=b := by
      obtain ⟨m,eq⟩ := mem_filter.mp (sub hw)
      exact ⟨(mem_erase.mp m).1,(mem_erase.mp m).2,eq⟩
    have nv : v∉A := fun h => (memA h).1 rfl
    refine ⟨insert v A,insert_subset mv (fun w m => (memA m).2.1),by simp [nv,card],
      fun w => if w=v then b else c w,?_⟩
    intro x mx y my ne ce
    rcases mem_insert.mp mx with rfl|ax
    · have ay : y∈A := (mem_insert.mp my).resolve_left ne.symm
      simpa using (memA ay).2.2
    · have xv := (memA ax).1
      rcases mem_insert.mp my with rfl|ay
      · simp only [if_neg xv] at ce ⊢
        rw [Finset.pair_comm]
        exact (memA ax).2.2.trans ce.symm
      · have yv := (memA ay).1
        simp only [if_neg xv,if_neg yv] at ce ⊢
        exact edges x ax y ay ne ce

/-- An explicit bound for ordinary graph Ramsey with three colours, valid on
an arbitrary finite set. -/
theorem graph_three {V : Type*} [DecidableEq V] (k : ℕ) (U : Finset V)
    (g : Finset V → Fin 3) (size : 4^(3*k) ≤ U.card) :
    ∃ S ⊆ U, S.card=k ∧ ∃ b : Fin 3, ∀ x ∈ S, ∀ y ∈ S, x≠y → g {x,y}=b := by
  obtain ⟨A,sub,ac,c,edges⟩ := select_vertices (3*k) U g size
  have cap : (univ : Finset (Fin 3)).card*k ≤ A.card := by simp [ac]
  obtain ⟨b,_,cf⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (fun w (_ : w∈A) => mem_univ (c w)) univ_nonempty cap
  obtain ⟨S,ss,sc⟩ := exists_subset_card_eq cf
  have each {x} (hx : x∈S) : x∈A ∧ c x=b := mem_filter.mp (ss hx)
  exact ⟨S,fun _ m => sub (each m).1,sc,b,fun x mx y my ne =>
    (edges x (each mx).1 y (each my).1 ne ((each mx).2.trans (each my).2.symm)).trans (each mx).2⟩

/-- Every k-set contains a triple with colour different from b. Iterated removal
therefore produces t disjoint such triples from k+3t vertices. -/
theorem pack_triples {V : Type*} [DecidableEq V] (t k : ℕ) (X : Finset V)
    (f : Finset V → Fin 3) (b : Fin 3) (space : k+3*t ≤ X.card)
    (hits : ∀ T ⊆ X, T.card=k → ∃ e ⊆ T, e.card=3 ∧ f e≠b) :
    ∃ F : Finset (Finset V), F.card=t ∧
      (∀ e ∈ F, e⊆X ∧ e.card=3 ∧ f e≠b) ∧
      ∀ e ∈ F, ∀ z ∈ F, e≠z → Disjoint e z := by
  classical
  induction t generalizing X with
  | zero => exact ⟨∅,rfl,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨T,tx,tc⟩ := exists_subset_card_eq (show k≤X.card by omega)
    obtain ⟨e,et,ec,eb⟩ := hits T tx tc
    have ex := et.trans tx
    have room : k+3*t ≤ (X\e).card := by rw [card_sdiff_of_subset ex,ec]; omega
    obtain ⟨F,fc,facts,pw⟩ := ih (X\e) room (fun T sub c => hits T (sub.trans sdiff_subset) c)
    have dis {z} (m : z∈F) : Disjoint e z := by
      apply Finset.disjoint_left.mpr
      intro w we wz
      exact (mem_sdiff.mp ((facts z m).1 wz)).2 we
    have ne : e∉F := by
      intro m
      obtain ⟨w,hw⟩ := card_pos.mp (show 0<e.card by omega)
      exact Finset.disjoint_left.mp (dis m) hw hw
    refine ⟨insert e F,by simp [ne,fc],?_,?_⟩
    · intro z m
      rcases mem_insert.mp m with rfl|mf
      · exact ⟨ex,ec,eb⟩
      · exact ⟨(facts z mf).1.trans sdiff_subset,(facts z mf).2⟩
    · intro z mz w mw diff
      rcases mem_insert.mp mz with rfl|zF
      · exact dis ((mem_insert.mp mw).resolve_left diff.symm)
      · rcases mem_insert.mp mw with rfl|wF
        · exact (dis zF).symm
        · exact pw z zF w wF diff

/-- With no monochromatic n-set, every sufficiently large vertex set has a
pivot whose link contains 10n vertices all of the same pair colour; n disjoint
triples inside that set share a different colour. Each triple and the pivot
form a tetrahedron with exactly three faces of one colour and one of another. -/
theorem find_fan {V : Type*} [DecidableEq V] (n : ℕ) (hn : 0<n)
    (U : Finset V) (f : Finset V → Fin 3) (size : 4^(30*n)+1 ≤ U.card)
    (avoid : ¬ ∃ T : Finset V, T.card=n ∧ ∃ b : Fin 3,
        ∀ e : Finset V, e⊆T → e.card=3 → f e=b) :
    ∃ v ∈ U, ∃ S ⊆ U.erase v, S.card=10*n ∧ ∃ b c : Fin 3, c≠b ∧
      (∀ x ∈ S, ∀ y ∈ S, x≠y → f (insert v {x,y})=b) ∧
      ∃ F : Finset (Finset V), F.card=n ∧
        (∀ e ∈ F, e⊆S ∧ e.card=3 ∧ f e=c) ∧
        ∀ e ∈ F, ∀ z ∈ F, e≠z → Disjoint e z := by
  classical
  obtain ⟨v,uv⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_succ_le size))
  have cu := card_erase_add_one uv
  have room : 4^(3*(10*n)) ≤ (U.erase v).card := by
    rw [show 3*(10*n)=30*n by omega]
    omega
  obtain ⟨S,su,sc,b,links⟩ := graph_three (10*n) (U.erase v) (fun e => f (insert v e)) room
  have hit : ∀ T ⊆ S, T.card=n → ∃ e ⊆ T, e.card=3 ∧ f e≠b := by
    intro T _ tc
    by_contra! fail
    exact avoid ⟨T,tc,b,fun e et ec => fail e et ec⟩
  obtain ⟨G,gc,edge,pw⟩ := pack_triples (3*n) n S f b (by omega) hit
  have enough : (univ : Finset (Fin 3)).card*n ≤ G.card := by simp [gc]
  obtain ⟨c,_,big⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (fun e (_ : e∈G) => mem_univ (f e)) univ_nonempty enough
  obtain ⟨F,ff,fc⟩ := exists_subset_card_eq big
  have each {e} (m : e∈F) : e∈G ∧ f e=c := mem_filter.mp (ff m)
  obtain ⟨e,fe⟩ := card_pos.mp (show 0<F.card by omega)
  have cb : c≠b := fun eq => (edge e (each fe).1).2.2 ((each fe).2.trans eq)
  refine ⟨v,uv,S,su,sc,b,c,cb,links,F,fc,?_,?_⟩
  · intro z m
    exact ⟨(edge z (each m).1).1,(edge z (each m).1).2.1,(each m).2⟩
  · intro z mz w mw diff
    exact pw z (each mz).1 w (each mw).1 diff

theorem main : H1 → H2 → OMA.R_Erdos564_erdos_564_R1.H2 := by
  rintro scale ⟨d,dp,localized⟩
  refine ⟨d,dp,?_⟩
  filter_upwards [scale,localized,eventually_ge_atTop 1] with n large hs positive
  obtain ⟨k,lower,kn,force⟩ := hs
  refine ⟨k,lower,?_⟩
  intro f
  by_cases mono : ∃ T : Finset (Fin (hypergraphRamsey 3 n)), T.card=n ∧
      ∃ b : Fin 3, ∀ e : Finset (Fin (hypergraphRamsey 3 n)), e⊆T → e.card=3 → f e=b
  · obtain ⟨T,tc,b,hb⟩ := mono
    obtain ⟨A,at',ac⟩ := exists_subset_card_eq (kn.trans_eq tc.symm)
    exact ⟨A,ac,b,fun e ea ce => hb e (ea.trans at') ce⟩
  · apply force f
    intro U bound
    exact find_fan n positive U f (by rcases bound with m|m <;> omega) mono

end OMA.R_Erdos564_erdos_564_R1_H2_R1
