import FormalConjectures.ErdosProblems.«1164»
import Mathlib

/-! A formal proof of the planar disc covering law of Dembo, Peres, Rosen and Zeitouni. -/

namespace RadialForests
noncomputable section

/-- At each level a parent stores its ordered list of child excursions. -/
abbrev Tree : List ℕ → Type
  | [] => Unit
  | _::tail => List (Tree tail)

def allocations (m k : ℕ) : Finset (Fin m →₀ ℕ) := Finset.univ.finsuppAntidiag k

def sizes {m : ℕ} (a : Fin m →₀ ℕ) := List.ofFn (fun i => a i)

lemma sizes_sum {m k : ℕ} {a : Fin m →₀ ℕ} (ha : a ∈ allocations m k) : (sizes a).sum=k := by
  simpa [sizes, List.sum_ofFn] using (Finset.mem_finsuppAntidiag.mp ha).1

lemma sizes_injective (m : ℕ) : Function.Injective (@sizes m) := by
  intro a b eq
  ext i
  exact congrFun (List.ofFn_injective eq) i

def assemble {m : ℕ} {α : Type} (p : (Fin m →₀ ℕ) × List α) : List (List α) :=
  (sizes p.1).splitLengths p.2

def forests : (counts : List ℕ) → ℕ → Finset (List (Tree counts))
  | [], m => by classical exact {List.replicate m ()}
  | k::tail, m => by classical exact ((allocations m k) ×ˢ (forests tail k)).image assemble

theorem roots {counts : List ℕ} {m : ℕ} {f : List (Tree counts)} (hf : f ∈ forests counts m) :
    f.length=m := by
  classical
  cases counts with
  | nil => simpa [forests] using congrArg List.length (Finset.mem_singleton.mp hf)
  | cons k tail =>
    obtain ⟨⟨a,g⟩,_,rfl⟩ := Finset.mem_image.mp hf
    simp [assemble,sizes,List.length_splitLengths]

/-- The product consists of one stars-and-bars coefficient for each
consecutive pair of generation sizes. -/
def multiplicity : List ℕ → ℕ → ℕ
  | [], _ => 1
  | k::tail, m => (m+k-1).choose k * multiplicity tail k

theorem forest_count (counts : List ℕ) (m : ℕ) : (forests counts m).card = multiplicity counts m := by
  classical
  induction counts generalizing m with
  | nil => simp [forests,multiplicity]
  | cons k tail ih =>
    unfold forests
    rw [Finset.card_image_of_injOn,Finset.card_product,ih]
    · simp [allocations,Finset.card_finsuppAntidiag_nat_eq_choose,multiplicity]
    · rintro ⟨a,f⟩ h ⟨b,g⟩ h' eq
      obtain ⟨ha,hf⟩ := Finset.mem_product.mp h
      obtain ⟨hb,hg⟩ := Finset.mem_product.mp h'
      have aLen : (sizes a).sum=f.length := (sizes_sum ha).trans (roots hf).symm
      have bLen : (sizes b).sum=g.length := (sizes_sum hb).trans (roots hg).symm
      change (sizes a).splitLengths f = (sizes b).splitLengths g at eq
      have e1 := congrArg (List.map List.length) eq
      rw [List.map_splitLengths_length _ _ aLen.le,List.map_splitLengths_length _ _ bLen.le] at e1
      have e2 := congrArg List.flatten eq
      rw [List.flatten_splitLengths _ _ aLen.ge,List.flatten_splitLengths _ _ bLen.ge] at e2
      exact Prod.ext (sizes_injective _ e1) e2

end
end RadialForests

namespace ForestWords
open RadialForests
noncomputable section

inductive Shape where
  | node (children : List Shape)

def shape : (counts : List ℕ) → Tree counts → Shape
  | [], _ => .node []
  | _::tail, t => .node (t.map (shape tail))

def body : (counts : List ℕ) → Tree counts → List Bool
  | [], _ => [false]
  | _::tail, t => (t.flatMap (fun x => true :: body tail x)) ++ [false]

def code (counts : List ℕ) (t : Tree counts) := true :: body counts t

theorem shape_injective (counts : List ℕ) : Function.Injective (shape counts) := by
  induction counts with
  | nil => intro a b _; exact Subsingleton.elim (α:=Unit) a b
  | cons k tail ih =>
    intro a b eq
    exact List.map_injective_iff.mpr ih (Shape.node.inj eq)

private def step : List (List Shape) → Bool → List (List Shape)
  | st,true => [] :: st
  | kids::acc::rest,false => (acc ++ [.node kids]) :: rest
  | _,false => []

def run (bits : List Bool) (st : List (List Shape)) := bits.foldl step st

private lemma run_append (a b : List Bool) (st) : run (a++b) st = run b (run a st) := by
  simp [run]

lemma run_flat {α : Type} (enc : α → List Bool) (parse : α → Shape)
    (h : ∀ (t : α) acc rest, run (enc t) (acc::rest) = (acc ++ [parse t]) :: rest)
    (f : List α) (acc : List Shape) (rest : List (List Shape)) :
    run (f.flatMap enc) (acc::rest) = (acc ++ f.map parse) :: rest := by
  induction f generalizing acc with
  | nil => simp [run]
  | cons x xs ih => simp only [List.flatMap_cons,run_append,h,ih,List.map_cons]; simp

theorem run_code (counts : List ℕ) (t : Tree counts) (acc : List Shape) (rest : List (List Shape)) :
    run (code counts t) (acc::rest) = (acc ++ [shape counts t]) :: rest := by
  induction counts generalizing acc rest with
  | nil => rfl
  | cons k tail ih =>
    change run (t.flatMap (code tail) ++ [false]) ([]::acc::rest) = _
    rw [run_append,run_flat (code tail) (shape tail) ih]
    rfl

end
end ForestWords

namespace ForestMass
open RadialForests ForestWords
noncomputable section

variable {M : Type} [CommMonoid M]

/-- u indexes outward transitions; v indexes inward transitions. Index zero
is the lowest level used by this forest. -/
def value (u v : ℕ → M) : (counts : List ℕ) → Tree counts → M
  | [], _ => u 0
  | k::tail, t =>
    ((t.map (fun x => v (k::tail).length * value u v tail x)).prod) * u (k::tail).length

def predicted (u v : ℕ → M) : List ℕ → ℕ → M
  | [], m => u 0 ^ m
  | k::tail, m => u (k::tail).length ^ m * v (k::tail).length ^ k * predicted u v tail k

private lemma distribute {α : Type} (f : α → M) (l : List α) (x : M) :
    (l.map (fun a => x*f a)).prod = x^l.length * (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,pow_succ]; ac_rfl

private lemma flatten_weights {α : Type} (f : α → M) (l : List (List α)) (x : M) :
    (l.map (fun a => (a.map f).prod * x)).prod = x^l.length * (l.flatten.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,pow_succ]; ac_rfl

theorem forest_value (u v : ℕ → M) (counts : List ℕ) (m : ℕ) (f : List (Tree counts))
    (hf : f ∈ forests counts m) : (f.map (value u v counts)).prod = predicted u v counts m := by
  classical
  induction counts generalizing m with
  | nil =>
    have eq : f = List.replicate m () := Finset.mem_singleton.mp hf
    subst f; simp [value,predicted]
  | cons k tail ih =>
    obtain ⟨⟨a,g⟩,hp,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨ha,hg⟩ := Finset.mem_product.mp hp
    have len := roots hg
    have sum := sizes_sum ha
    have flat : (assemble (a,g)).flatten = g := List.flatten_splitLengths _ _ (by omega)
    have size : (assemble (a,g)).length = m := by simp [assemble,sizes,List.length_splitLengths]
    change ((assemble (a,g)).map (fun (t : List (Tree tail)) => (t.map (fun x => v (k::tail).length * value u v tail x)).prod * u (k::tail).length)).prod = _
    rw [flatten_weights,flat,size,distribute,len,ih _ g hg]
    simp [predicted,mul_assoc]

theorem length_value (counts : List ℕ) (t : Tree counts) :
    (value (M:=Multiplicative ℕ) (fun _ => Multiplicative.ofAdd 1) (fun _ => Multiplicative.ofAdd 1)
      counts t).toAdd = (body counts t).length := by
  induction counts with
  | nil => rfl
  | cons k tail ih =>
    change _ = (t.flatMap (code tail) ++ [false]).length
    rw [List.length_append]
    change _ + 1 = _ + 1
    congr 1
    induction t with
    | nil => rfl
    | cons x xs indu =>
      change (1 + (value (M:=Multiplicative ℕ) (fun _ => Multiplicative.ofAdd 1) (fun _ => Multiplicative.ofAdd 1) tail x).toAdd) + _ = (code tail x ++ xs.flatMap (code tail)).length
      rw [List.length_append,ih x]
      exact congrArg₂ Nat.add (show 1+(body tail x).length=(code tail x).length by simp [code,Nat.add_comm]) indu

lemma predicted_length (counts : List ℕ) (m : ℕ) :
    (predicted (M:=Multiplicative ℕ) (fun _ => Multiplicative.ofAdd 1) (fun _ => Multiplicative.ofAdd 1)
      counts m).toAdd = m + 2*counts.sum := by
  induction counts generalizing m with
  | nil => simp [predicted]
  | cons k tail ih => simp [predicted,ih]; omega

end
end ForestMass

namespace ForestConcatenation
open RadialForests ForestWords ForestMass
noncomputable section

def bits (counts : List ℕ) (f : List (Tree counts)) := f.flatMap (code counts)

theorem injective (counts : List ℕ) : Function.Injective (bits counts) := by
  intro f g eq
  have e := congrArg (fun xs => ForestWords.run xs [[]]) eq
  change ForestWords.run (f.flatMap (code counts)) ([]::[]) = ForestWords.run (g.flatMap (code counts)) ([]::[]) at e
  rw [ForestWords.run_flat _ _ (ForestWords.run_code counts),ForestWords.run_flat _ _ (ForestWords.run_code counts)] at e
  exact List.map_injective_iff.mpr (shape_injective counts) (by simpa using e)

theorem bits_length (counts : List ℕ) (m : ℕ) (f : List (Tree counts)) (hf : f ∈ forests counts m) :
    (bits counts f).length = 2*(m+counts.sum) := by
  let u : ℕ → Multiplicative ℕ := fun _ => Multiplicative.ofAdd 1
  have eq := congrArg Multiplicative.toAdd (forest_value u u counts m f hf)
  rw [predicted_length] at eq
  have aux (xs : List (Tree counts)) : (bits counts xs).length =
      xs.length + ((xs.map (value u u counts)).prod).toAdd := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change (code counts x ++ bits counts xs).length = _ + (_ * _ : Multiplicative ℕ).toAdd
      rw [List.length_append,ih]
      change ((body counts x).length+1) + _ = (xs.length+1) + ((value u u counts x).toAdd + _)
      rw [length_value]
      change ((body counts x).length+1) + (xs.length + ((xs.map (value u u counts)).prod).toAdd) = (xs.length+1) + ((body counts x).length + ((xs.map (value u u counts)).prod).toAdd)
      omega
  rw [aux,eq,roots hf]; omega

def words (counts : List ℕ) (m : ℕ) : Finset (List Bool) := (forests counts m).image (bits counts)

theorem words_card (counts : List ℕ) (m : ℕ) : (words counts m).card = multiplicity counts m := by
  rw [words,Finset.card_image_of_injective _ (injective counts),forest_count]

end
end ForestConcatenation

namespace DistinctProfiles
open RadialForests ForestWords ForestConcatenation
noncomputable section

def children : Shape → List Shape | .node c => c

def readSizes : ℕ → List Shape → List ℕ
  | 0,_ => []
  | d+1, f => f.length :: readSizes d (f.flatMap children)

theorem shape_eq {cs ds : List ℕ} {f : List (Tree cs)} {g : List (Tree ds)}
    (h : bits cs f = bits ds g) : f.map (shape cs) = g.map (shape ds) := by
  have p := congrArg (fun xs => ForestWords.run xs [[]]) h
  change ForestWords.run (f.flatMap (code cs)) ([]::[]) = ForestWords.run (g.flatMap (code ds)) ([]::[]) at p
  rw [ForestWords.run_flat _ _ (ForestWords.run_code cs),ForestWords.run_flat _ _ (ForestWords.run_code ds)] at p
  simpa using p

theorem read_profile (cs : List ℕ) (m : ℕ) (f : List (Tree cs)) (hf : f ∈ forests cs m) :
    readSizes (cs.length+1) (f.map (shape cs)) = m::cs := by
  classical
  have len := roots hf
  induction cs generalizing m with
  | nil => simp [readSizes,len]
  | cons k tail ih =>
    obtain ⟨⟨a,g⟩,hp,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨ha,hg⟩ := Finset.mem_product.mp hp
    have flat : (assemble (a,g)).flatten=g := List.flatten_splitLengths _ _ (by rw [sizes_sum ha,roots hg])
    change (List.map _ _).length :: readSizes (tail.length+1) ((List.map (shape (k::tail)) (assemble (a,g))).flatMap children) = _
    rw [List.length_map,len]
    congr 1
    have flatmap (xs : List (List (Tree tail))) : (xs.map (shape (k::tail))).flatMap children = xs.flatten.map (shape tail) := by
      induction xs with
      | nil => rfl
      | cons x xs ih' => simp only [List.map_cons,List.flatMap_cons,List.flatten_cons,List.map_append,ih']; rfl
    rw [flatmap,flat]; exact ih _ g hg (roots hg)

theorem unique {cs ds : List ℕ} {m : ℕ} (height : cs.length=ds.length)
    {w : List Bool} (hw : w ∈ words cs m) (hw' : w ∈ words ds m) : cs=ds := by
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨g,hg,e⟩ := Finset.mem_image.mp hw'
  have h := congrArg (readSizes (cs.length+1)) (shape_eq e.symm)
  rw [read_profile cs m f hf,height,read_profile ds m g hg] at h
  exact (List.cons.inj h).2

end
end DistinctProfiles

namespace WalkRestart
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
abbrev law := Measure.infinitePi (fun _ : ℕ => ν)

def past (m : ℕ) (w : ℕ → α) (i : Fin m) := w i
def future (m : ℕ) (w : ℕ → α) (i : ℕ) := w (m+i)

private lemma independent (m : ℕ) : IndepFun (past (α := α) m) (future m) (law ν) := by
  let coordSpace (i : ℕ) := MeasurableSpace.comap (fun w : ℕ → α => w i) inferInstance
  have hle (i : ℕ) : coordSpace i ≤ (inferInstance : MeasurableSpace (ℕ → α)) := (measurable_pi_apply i).comap_le
  have hi : iIndep coordSpace (law ν) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ x => x) (fun _ => measurable_id)
  have disj : Disjoint (Iio m) (Ici m) := Set.Iio_disjoint_Ici le_rfl
  have h := indep_iSup_of_disjoint hle hi disj
  apply indep_of_indep_of_le h
  · simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    apply iSup_le
    intro i
    exact le_iSup_of_le i.val (le_iSup_of_le i.isLt le_rfl)
  · simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    apply iSup_le
    intro i
    exact le_iSup_of_le (m+i) (le_iSup_of_le (show m ≤ m+i by omega) le_rfl)

private lemma tail_law (m : ℕ) : (law ν).map (future (α := α) m) = law ν := by
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ν) (f := fun i => m+i)
    (fun _ _ h => Nat.add_left_cancel h)

/-- An event decided by the prefix is independent of the path restarted
after that prefix, and the restarted path has the original product law. -/
theorem after_prefix (m : ℕ) (A : Set (Fin m → α)) (B : Set (ℕ → α))
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    law ν (past m ⁻¹' A ∩ future m ⁻¹' B) = law ν (past m ⁻¹' A) * law ν B := by
  rw [(independent ν m).measure_inter_preimage_eq_mul A B ha hb]
  congr 1
  calc
    _ = ((law ν).map (future m)) B := (Measure.map_apply (by unfold future; fun_prop) hb).symm
    _ = _ := congrArg (fun ρ : Measure (ℕ → α) => ρ B) (tail_law ν m)

/-- A countable partition by stopping time and recorded state. On each piece
the restart law is the original one, even if its target depends on the state. -/
theorem after_stopping {ι : Type*} [Countable ι] (time : ι → ℕ)
    (A : (i : ι) → Set (Fin (time i) → α)) (B : ι → Set (ℕ → α))
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (fun i j => Disjoint (past (time i) ⁻¹' A i) (past (time j) ⁻¹' A j))) :
    law ν (⋃ i, past (time i) ⁻¹' A i ∩ future (time i) ⁻¹' B i) =
      ∑' i, law ν (past (time i) ⁻¹' A i) * law ν (B i) := by
  rw [measure_iUnion]
  · exact tsum_congr (fun i => after_prefix ν _ _ _ (hA i) (hB i))
  · exact fun i j h => (hd h).mono inter_subset_left inter_subset_left
  · intro i
    exact ((hA i).preimage (by unfold past; fun_prop)).inter
      ((hB i).preimage (by unfold future; fun_prop))

/-- A probability after a stopping history is bounded by the total history
mass times uniform bounds for the restarted event. -/
theorem after_stopping_bounds {ι : Type*} [Countable ι] (time : ι → ℕ)
    (A : (i : ι) → Set (Fin (time i) → α)) (B : ι → Set (ℕ → α))
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (fun i j => Disjoint (past (time i) ⁻¹' A i) (past (time j) ⁻¹' A j)))
    (p q : ℝ≥0∞) (hv : ∀ i, A i ≠ ∅ → p ≤ law ν (B i) ∧ law ν (B i) ≤ q) :
    let sum := ∑' i, law ν (past (time i) ⁻¹' A i)
    let event := ⋃ i, past (time i) ⁻¹' A i ∩ future (time i) ⁻¹' B i
    sum*p ≤ law ν event ∧ law ν event ≤ sum*q := by
  classical
  dsimp only
  rw [after_stopping ν _ _ _ hA hB hd, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
  have bounds (i : ι) : law ν (past (time i) ⁻¹' A i) * p ≤ law ν (past (time i) ⁻¹' A i) * law ν (B i) ∧
      law ν (past (time i) ⁻¹' A i) * law ν (B i) ≤ law ν (past (time i) ⁻¹' A i) * q := by
    by_cases h : A i = ∅
    · simp [h]
    · exact ⟨by gcongr; exact (hv i h).1, by gcongr; exact (hv i h).2⟩
  exact ⟨ENNReal.tsum_le_tsum fun i => (bounds i).1, ENNReal.tsum_le_tsum fun i => (bounds i).2⟩

/-- Uniform conditional bounds may be multiplied over any number of excursions,
even when their successive starting states and durations depend on the past.
The history label fixes the stopping time and the state for the next excursion. -/
theorem count_bounds {ι σ : Type*} [Countable ι] (valid : σ → Prop)
    (time : σ → ι → ℕ) (next : σ → ι → σ)
    (A : (z : σ) → (i : ι) → Set (Fin (time z i) → α))
    (hA : ∀ z i, MeasurableSet (A z i))
    (disj : ∀ z, Pairwise (fun i j => Disjoint
      (past (time z i) ⁻¹' A z i) (past (time z j) ⁻¹' A z j)))
    (E : ℕ → σ → Set (ℕ → α)) (hE : ∀ k z, MeasurableSet (E k z))
    (base : ∀ z, E 0 z = univ)
    (step : ∀ k z, E (k+1) z = ⋃ i,
      past (time z i) ⁻¹' A z i ∩ future (time z i) ⁻¹' E k (next z i))
    (preserves : ∀ z i, valid z → A z i ≠ ∅ → valid (next z i))
    (p q : ℝ≥0∞)
    (one : ∀ z, valid z →
      p ≤ ∑' i, law ν (past (time z i) ⁻¹' A z i) ∧
      (∑' i, law ν (past (time z i) ⁻¹' A z i)) ≤ q)
    (k : ℕ) (z : σ) (hz : valid z) :
    p^k ≤ law ν (E k z) ∧ law ν (E k z) ≤ q^k := by
  classical
  induction k generalizing z with
  | zero => simp [base, measure_univ]
  | succ k ih =>
    rw [step]
    have h := after_stopping_bounds ν (time z) (A z) (fun i => E k (next z i))
      (hA z) (fun i => hE k (next z i)) (disj z) (p^k) (q^k) (fun i hi => ih _ (preserves _ _ hz hi))
    obtain ⟨hl,hu⟩ := one z hz
    rw [pow_succ', pow_succ']
    exact ⟨le_trans (by gcongr) h.1, le_trans h.2 (by gcongr)⟩

/-- Every positive-probability finite block occurs almost surely somewhere
along an iid sequence. The test uses disjoint consecutive blocks. -/
theorem ae_block_occurs (d : ℕ) (A : Set (Fin d → α)) (hA : MeasurableSet A)
    (hpos : 0 < (law ν).real (past d ⁻¹' A)) :
    ∀ᵐ w ∂law ν, ∃ k : ℕ, (fun i : Fin d => w (k+i)) ∈ A := by
  let test := past (α := α) d ⁻¹' A
  have hm : MeasurableSet test := hA.preimage (by unfold past; fun_prop)
  let miss : ℕ → Set (ℕ → α) := Nat.rec univ (fun _ B => testᶜ ∩ future d ⁻¹' B)
  have hmiss (m : ℕ) : MeasurableSet (miss m) := by
    induction m with
    | zero => exact MeasurableSet.univ
    | succ m ih => exact hm.compl.inter (ih.preimage (by unfold future; fun_prop))
  have prob (m : ℕ) : (law ν).real (miss m) = ((law ν).real testᶜ)^m := by
    induction m with
    | zero => simp [miss]
    | succ m ih =>
      have hh := after_prefix ν d Aᶜ (miss m) hA.compl (hmiss m)
      change law ν (miss (m+1)) = law ν testᶜ * law ν (miss m) at hh
      simp only [measureReal_def, hh, ENNReal.toReal_mul] at ih ⊢
      rw [ih, pow_succ']
  let never := {w : ℕ → α | ¬∃ k : ℕ, (fun i : Fin d => w (k+i)) ∈ A}
  have incl (m : ℕ) : never ⊆ miss m := by
    induction m with
    | zero => exact subset_univ _
    | succ m ih =>
      intro w hw
      refine ⟨fun h => hw ⟨0, by
        change (fun i : Fin d => w i) ∈ A at h
        simpa only [Nat.zero_add] using h⟩, ih ?_⟩
      rintro ⟨k,hk⟩
      exact hw ⟨d+k, by simpa [future, Nat.add_assoc] using hk⟩
  have hlt : (law ν).real testᶜ < 1 := by
    rw [measureReal_compl hm, probReal_univ]
    linarith
  have hzero : (law ν).real never ≤ 0 :=
    le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := (law ν).real never))
      (tendsto_pow_atTop_nhds_zero_of_lt_one measureReal_nonneg hlt)
      (fun m => (measureReal_mono (μ := law ν) (incl m)).trans_eq (prob m))
  exact ae_iff.mpr ((measureReal_eq_zero_iff).mp (le_antisymm hzero measureReal_nonneg))
end
end WalkRestart

namespace MarkedRestart
open MeasureTheory Set WalkRestart
open scoped ENNReal
noncomputable section

/-- Each finite history records a mark, its duration, and the next state. -/
structure Kernel (α σ ι : Type*) [MeasurableSpace α] where
  time : Bool → σ → ι → ℕ
  next : Bool → σ → ι → σ
  label : (b : Bool) → (z : σ) → (i : ι) → Set (Fin (time b z i) → α)
  meas : ∀ b z i, MeasurableSet (label b z i)
  disj : ∀ z, Pairwise (fun h j : Bool × ι =>
    Disjoint (past (time h.1 z h.2) ⁻¹' label h.1 z h.2) (past (time j.1 z j.2) ⁻¹' label j.1 z j.2))

variable {α σ ι : Type*} [MeasurableSpace α] [Countable ι] (K : Kernel α σ ι)
variable (ν : Measure α) [IsProbabilityMeasure ν]

def trace : (n : ℕ) → (Fin n → Bool) → σ → Set (ℕ → α)
  | 0, _, _ => univ
  | n+1, bits, z => ⋃ i : ι, past (K.time (bits 0) z i) ⁻¹' K.label (bits 0) z i ∩
      future (K.time (bits 0) z i) ⁻¹' trace n (fun j => bits j.succ) (K.next (bits 0) z i)

lemma measurable_trace (n : ℕ) (bits : Fin n → Bool) (z : σ) : MeasurableSet (trace K n bits z) := by
  induction n generalizing z with
  | zero => exact MeasurableSet.univ
  | succ n ih =>
    refine MeasurableSet.iUnion fun i => MeasurableSet.inter ?_ ?_
    · exact (K.meas _ _ _).preimage (by unfold past; fun_prop)
    · exact (ih _ _).preimage (by unfold future; fun_prop)

def mass (b : Bool) (z : σ) := ∑' i : ι, law ν (past (K.time b z i) ⁻¹' K.label b z i)

end
end MarkedRestart

namespace LatticeAnnulus
noncomputable section

def energy (x y : ℝ) := x^2 + y^2

def avg (f : ℝ → ℝ → ℝ) (x y : ℝ) :=
  (f (x+1) y + f (x-1) y + f x (y+1) + f x (y-1)) / 4

def lower (x y : ℝ) := Real.log (energy x y + 1)
def upper (x y : ℝ) := Real.log (energy x y - 1)

private lemma log4 (A B C D : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) :
    Real.log (A*B*C*D) = Real.log A + Real.log B + Real.log C + Real.log D := by
  rw [Real.log_mul (by positivity) hD.ne', Real.log_mul (by positivity) hC.ne', Real.log_mul hA.ne' hB.ne']

/-- The lower barrier is subharmonic even at the origin. -/
theorem lower_subharmonic (x y : ℝ) : lower x y ≤ avg lower x y := by
  let E := energy x y
  have hE : 0 ≤ E := by dsimp [E, energy]; positivity
  have positive (x y : ℝ) : 0 < energy x y + 1 := by unfold energy; positivity
  have prodBound : (E+1)^4 ≤ (energy (x+1) y + 1)*(energy (x-1) y + 1)*
      (energy x (y+1) + 1)*(energy x (y-1) + 1) := by
    have identity : (energy (x+1) y + 1)*(energy (x-1) y + 1)*
        (energy x (y+1) + 1)*(energy x (y-1) + 1) - (E+1)^4 =
        2*E^2 + 12*E + 15 + 16*(x*y)^2 := by dsimp [E, energy]; ring
    linarith [sq_nonneg E, sq_nonneg (x*y)]
  have h := Real.log_le_log (by positivity) prodBound
  rw [log4 _ _ _ _ (positive _ _) (positive _ _) (positive _ _) (positive _ _), Real.log_pow] at h
  unfold avg lower
  change Real.log (E+1) ≤ _
  push_cast at h
  linarith

private lemma positive_neighbor {x y : ℝ} (h : 4 < energy x y) :
    0 < energy (x+1) y - 1 ∧ 0 < energy (x-1) y - 1 ∧
    0 < energy x (y+1) - 1 ∧ 0 < energy x (y-1) - 1 := by
  unfold energy at *
  have h1 (u v : ℝ) (hu : 4 < u^2 + v^2) : 0 < u^2 + v^2 - 2*u := by
    by_cases hle : u ≤ 2
    · linarith
    · nlinarith [mul_pos (show 0 < u by linarith) (show 0 < u - 2 by linarith), sq_nonneg v]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [h1 x y h, h1 (-x) y (by nlinarith),
    h1 y x (by nlinarith), h1 (-y) x (by nlinarith)]

/-- Outside radius two the upper barrier is superharmonic. -/
theorem upper_superharmonic {x y : ℝ} (hin : 4 < energy x y) : avg upper x y ≤ upper x y := by
  let E := energy x y
  have hE : 4 < E := hin
  obtain ⟨hA,hB,hC,hD⟩ := positive_neighbor hin
  have prodBound : (energy (x+1) y - 1)*(energy (x-1) y - 1)*
      (energy x (y+1) - 1)*(energy x (y-1) - 1) ≤ (E-1)^4 := by
    have identity : (E-1)^4 - (energy (x+1) y - 1)*(energy (x-1) y - 1)*
        (energy x (y+1) - 1)*(energy x (y-1) - 1) =
        2*(E-1)^2 - 1 + 4*(x^2-y^2)^2 := by dsimp [E, energy]; ring
    nlinarith [sq_nonneg (x^2-y^2), sq_nonneg (E-4)]
  have h := Real.log_le_log (mul_pos (mul_pos (mul_pos hA hB) hC) hD) prodBound
  rw [log4 _ _ _ _ hA hB hC hD, Real.log_pow] at h
  unfold avg upper
  change _ ≤ Real.log (E-1)
  push_cast at h
  linarith

/-- Each neighbor of a point in the annulus lies in the annulus enlarged by one. -/
private lemma neighbor_range {r R x y : ℝ} (hr : 2 < r) (hrR : r < R)
    (hlo : r^2 < energy x y) (hhi : energy x y < R^2) :
    ∀ d ∈ ({(1,0),(-1,0),(0,1),(0,-1)} : Finset (ℝ × ℝ)),
      (r-1)^2 ≤ energy (x+d.1) (y+d.2) ∧ energy (x+d.1) (y+d.2) ≤ (R+1)^2 := by
  classical
  have shift (u v : ℝ) (s : ℝ) (hs : 0 ≤ s) (he : energy u v ≤ s^2) :
      energy (u+1) v ≤ (s+1)^2 ∧ energy (u-1) v ≤ (s+1)^2 := by
    unfold energy at *
    have hsq : u^2 ≤ s^2 := by linarith [sq_nonneg v]
    have habs : |u| ≤ s := (sq_le_sq₀ (abs_nonneg u) hs).mp (by simpa using hsq)
    rw [abs_le] at habs
    constructor <;> nlinarith
  have hR : 0 ≤ R := by linarith
  have hsmall : 0 ≤ r-1 := by linarith
  have hswap : ∀ u v, energy u v = energy v u := by intros; unfold energy; ring
  have lo (u v : ℝ) (hu : r^2 < energy u v) :
      (r-1)^2 ≤ energy (u+1) v ∧ (r-1)^2 ≤ energy (u-1) v := by
    constructor <;> by_contra! h
    · have h' := (shift (u+1) v _ hsmall h.le).2
      simp only [add_sub_cancel_right, sub_add_cancel] at h'
      linarith
    · have h' := (shift (u-1) v _ hsmall h.le).1
      simp only [sub_add_cancel] at h'
      linarith
  have hx := shift x y R hR hhi.le
  have hy := shift y x R hR (by rw [hswap y x]; exact hhi.le)
  have lx := lo x y hlo
  have ly := lo y x (by rwa [hswap y x])
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> simp only [add_zero, ← sub_eq_add_neg]
  · exact ⟨lx.1,hx.1⟩
  · exact ⟨lx.2,hx.2⟩
  · rw [hswap]; exact ⟨ly.1,hy.1⟩
  · rw [hswap]; exact ⟨ly.2,hy.2⟩

/-- Upper-exit probability by time m. Setting the unresolved payoff to one
also counts paths that have reached neither boundary at the deadline. -/
def cross (r R unresolved : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, x, y => if R^2 ≤ energy x y then 1 else if energy x y ≤ r^2 then 0 else unresolved
  | m+1, x, y => if R^2 ≤ energy x y then 1 else if energy x y ≤ r^2 then 0
      else avg (cross r R unresolved m) x y

private def band (f : ℝ → ℝ → ℝ) (x y : ℝ) (l u : ℝ) :=
  l + (u-l) * f x y

private lemma avg_band (f : ℝ → ℝ → ℝ) (x y l u : ℝ) :
    avg (fun a b => band f a b l u) x y = band (avg f) x y l u := by
  unfold avg band
  ring

private lemma avg_compare {f g : ℝ → ℝ → ℝ} {x y : ℝ}
    (h : ∀ d ∈ ({(1,0),(-1,0),(0,1),(0,-1)} : Finset (ℝ × ℝ)),
      f (x+d.1) (y+d.2) ≤ g (x+d.1) (y+d.2)) : avg f x y ≤ avg g x y := by
  have h1 := h (1,0) (by simp)
  have h2 := h (-1,0) (by simp)
  have h3 := h (0,1) (by simp)
  have h4 := h (0,-1) (by simp)
  simp only [add_zero, ← sub_eq_add_neg] at h1 h2 h3 h4
  unfold avg
  linarith

/-- The lower logarithmic barrier bounds the probability of reaching the
outer boundary plus the probability of surviving to the deadline. -/
theorem lower_crossing_bound {r R x y : ℝ} (hr : 2 < r) (hrR : r < R)
    (hx : (r-1)^2 ≤ energy x y) (hX : energy x y ≤ (R+1)^2) (m : ℕ) :
    lower x y ≤ Real.log (r^2+1) +
      (Real.log ((R+1)^2+1) - Real.log (r^2+1)) * cross r R 1 m x y := by
  let l := Real.log (r^2+1)
  let u := Real.log ((R+1)^2+1)
  change lower x y ≤ band (cross r R 1 m) x y l u
  induction m generalizing x y with
  | zero =>
    have h1 : lower x y ≤ u := Real.log_le_log (by unfold energy; positivity) (by dsimp [energy] at *; linarith)
    by_cases hR : R^2 ≤ energy x y
    · simpa [band, cross, hR] using h1
    by_cases h0 : energy x y ≤ r^2
    · have hl : lower x y ≤ l := Real.log_le_log (by unfold energy; positivity) (by linarith)
      simpa [band, cross, hR, h0] using hl
    · simpa [band, cross, hR, h0] using h1
  | succ m ih =>
    by_cases hR : R^2 ≤ energy x y
    · have hu : lower x y ≤ u := Real.log_le_log (by unfold energy; positivity) (by linarith)
      simpa [band, cross, hR] using hu
    by_cases h0 : energy x y ≤ r^2
    · have hl : lower x y ≤ l := Real.log_le_log (by unfold energy; positivity) (by linarith)
      simpa [band, cross, hR, h0] using hl
    have range := neighbor_range hr hrR (lt_of_not_ge h0) (lt_of_not_ge hR)
    have hh : avg lower x y ≤ avg (fun a b => band (cross r R 1 m) a b l u) x y :=
      avg_compare (fun d hd => ih (range d hd).1 (range d hd).2)
    rw [avg_band] at hh
    simpa [band, cross, hR, h0] using (lower_subharmonic x y).trans hh

/-- The upper logarithmic barrier bounds the probability of reaching the
outer boundary first by any fixed deadline. -/
theorem upper_crossing_bound {r R x y : ℝ} (hr : 2 < r) (hrR : r < R)
    (hx : (r-1)^2 ≤ energy x y) (hX : energy x y ≤ (R+1)^2) (m : ℕ) :
    Real.log ((r-1)^2-1) +
      (Real.log (R^2-1) - Real.log ((r-1)^2-1)) * cross r R 0 m x y ≤ upper x y := by
  let l := Real.log ((r-1)^2-1)
  let u := Real.log (R^2-1)
  have pos : 0 < (r-1)^2-1 := by nlinarith [sq_nonneg (r-2)]
  have posR : 0 < R^2-1 := by nlinarith [sq_nonneg (R-2)]
  change band (cross r R 0 m) x y l u ≤ upper x y
  induction m generalizing x y with
  | zero =>
    by_cases hR : R^2 ≤ energy x y
    · have hu : u ≤ upper x y := Real.log_le_log posR (by linarith)
      simpa [band, cross, hR] using hu
    · have hl : l ≤ upper x y := Real.log_le_log pos (by linarith)
      simpa [band, cross, hR] using hl
  | succ m ih =>
    by_cases hR : R^2 ≤ energy x y
    · have hu : u ≤ upper x y := Real.log_le_log posR (by linarith)
      simpa [band, cross, hR] using hu
    by_cases h0 : energy x y ≤ r^2
    · have hl : l ≤ upper x y := Real.log_le_log pos (by linarith)
      simpa [band, cross, hR, h0] using hl
    have range := neighbor_range hr hrR (lt_of_not_ge h0) (lt_of_not_ge hR)
    have hh : avg (fun a b => band (cross r R 0 m) a b l u) x y ≤ avg upper x y :=
      avg_compare (fun d hd => ih (range d hd).1 (range d hd).2)
    rw [avg_band] at hh
    have hs := upper_superharmonic (x := x) (y := y) (by nlinarith [sq_nonneg (r-2)])
    simpa [band, cross, hR, h0] using hh.trans hs
private lemma cross_range (r R v : ℝ) (hv : 0 ≤ v ∧ v ≤ 1) (m : ℕ) (x y : ℝ) :
    0 ≤ cross r R v m x y ∧ cross r R v m x y ≤ 1 := by
  induction m generalizing x y with
  | zero => simp only [cross]; split <;> (try split) <;> first | exact hv | norm_num
  | succ m ih =>
    simp only [cross]
    split
    · norm_num
    split
    · norm_num
    unfold avg
    constructor <;> linarith [(ih (x+1) y).1, (ih (x-1) y).1, (ih x (y+1)).1,
      (ih x (y-1)).1, (ih (x+1) y).2, (ih (x-1) y).2, (ih x (y+1)).2, (ih x (y-1)).2]

/-- The probability of observing neither boundary through m steps is bounded
by the available squared radius divided by the deadline. -/
theorem unresolved_bound {r R x y : ℝ} (hr : 2 < r) (hrR : r < R)
    (hx : (r-1)^2 ≤ energy x y) (hX : energy x y ≤ (R+1)^2) (m : ℕ) :
    m * (cross r R 1 m x y - cross r R 0 m x y) ≤ (R+1)^2 - energy x y := by
  induction m generalizing x y with
  | zero => simp; linarith
  | succ m ih =>
    by_cases hR : R^2 ≤ energy x y
    · simp [cross, hR, hX]
    by_cases h0 : energy x y ≤ r^2
    · simp [cross, hR, h0, hX]
    have range := neighbor_range hr hrR (lt_of_not_ge h0) (lt_of_not_ge hR)
    have hh : avg (fun a b => m * (cross r R 1 m a b - cross r R 0 m a b)) x y ≤
        avg (fun a b => (R+1)^2 - energy a b) x y :=
      avg_compare (fun d hd => ih (range d hd).1 (range d hd).2)
    have h1 := (cross_range r R 1 (by norm_num) (m+1) x y).2
    have h2 := (cross_range r R 0 (by norm_num) (m+1) x y).1
    have drift : avg energy x y = energy x y + 1 := by unfold avg energy; ring
    simp only [cross, if_neg hR, if_neg h0, Nat.cast_succ] at h1 h2 ⊢
    unfold avg at hh h1 h2 drift ⊢
    nlinarith

private lemma cross_mono (r R x y : ℝ) : Monotone (fun m => cross r R 0 m x y) := by
  apply monotone_nat_of_le_succ
  intro m
  induction m generalizing x y with
  | zero =>
    by_cases hR : R^2 ≤ energy x y
    · simp [cross, hR]
    · simpa [cross, hR] using (cross_range r R 0 (by norm_num) 1 x y).1
  | succ m ih =>
    by_cases hR : R^2 ≤ energy x y
    · simp [cross, hR]
    by_cases h0 : energy x y ≤ r^2
    · simp [cross, hR, h0]
    · simp only [cross, if_neg hR, if_neg h0]
      exact avg_compare (fun _ _ => ih _ _)

/-- Limit of the increasing finite-horizon outer-first probabilities. -/
def outerFirst (r R x y : ℝ) := ⨆ m : ℕ, cross r R 0 m x y

private lemma cross_limit (r R x y : ℝ) : Filter.Tendsto (fun m => cross r R 0 m x y)
    Filter.atTop (nhds (outerFirst r R x y)) := by
  apply tendsto_atTop_ciSup (cross_mono r R x y)
  exact ⟨1, by rintro _ ⟨m,rfl⟩; exact (cross_range _ _ _ (by norm_num) m x y).2⟩

/-- Explicit two-sided bounds on the probability of reaching radius R before
returning to the closed radius-r disc. The unit margins account for overshoot. -/
theorem annulus_hitting_bounds {r R x y : ℝ} (hr : 2 < r) (hrR : r < R)
    (hx : (r-1)^2 ≤ energy x y) (hX : energy x y ≤ (R+1)^2) :
    (lower x y - Real.log (r^2+1)) / (Real.log ((R+1)^2+1) - Real.log (r^2+1)) ≤
      outerFirst r R x y ∧
    outerFirst r R x y ≤ (upper x y - Real.log ((r-1)^2-1)) /
      (Real.log (R^2-1) - Real.log ((r-1)^2-1)) := by
  let l := Real.log (r^2+1)
  let u := Real.log ((R+1)^2+1)
  let l' := Real.log ((r-1)^2-1)
  let u' := Real.log (R^2-1)
  have hgap : 0 < u-l := sub_pos.mpr (Real.log_lt_log (by positivity)
    (by nlinarith [mul_pos (show 0 < R+1-r by linarith) (show 0 < R+1+r by linarith)]))
  have hgap' : 0 < u'-l' := sub_pos.mpr (Real.log_lt_log (by nlinarith [sq_nonneg (r-2)])
    (by nlinarith [mul_pos (show 0 < R-(r-1) by linarith) (show 0 < R+(r-1) by linarith)]))
  have hc := cross_limit r R x y
  constructor
  · apply (div_le_iff₀ hgap).mpr
    have hl : lower x y ≤ l + (u-l) * outerFirst r R x y := by
      have hlim := hc.add (tendsto_const_div_atTop_nhds_zero_nat ((R+1)^2 - energy x y))
      rw [add_zero] at hlim
      apply le_of_tendsto_of_tendsto tendsto_const_nhds
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hlim))
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have he := unresolved_bound hr hrR hx hX m
      have hs : cross r R 1 m x y - cross r R 0 m x y ≤ ((R+1)^2 - energy x y)/m :=
        (le_div_iff₀ hm').mpr (by simpa [mul_comm] using he)
      exact (lower_crossing_bound hr hrR hx hX m).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (by linarith) hgap.le) l)
    linarith
  · apply (le_div_iff₀ hgap').mpr
    have hu : l' + (u'-l') * outerFirst r R x y ≤ upper x y := by
      apply le_of_tendsto_of_tendsto' (tendsto_const_nhds.add (tendsto_const_nhds.mul hc))
        tendsto_const_nhds
      exact upper_crossing_bound hr hrR hx hX
    linarith
open MeasureTheory Erdos1164 Erdos1165
open scoped ENNReal

private abbrev Site := ℤ × ℤ
private abbrev stepLaw : Measure Site := ProbabilityTheory.cond Measure.count steps
private abbrev moves : Finset Site := {(1,0),(-1,0),(0,1),(0,-1)}
private lemma coe_moves : (↑moves : Set Site) = steps := by simp [moves, steps]
private lemma count_moves : Measure.count steps = 4 := by
  rw [← coe_moves, Measure.count_apply_finset]
  have hc : moves.card = 4 := by decide
  simp [hc]
private instance : IsProbabilityMeasure stepLaw :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by rw [count_moves]; norm_num)
    (by rw [count_moves]; norm_num)

private lemma stepLaw_eq : stepLaw = (4 : ℝ≥0∞)⁻¹ •
    (Measure.dirac (1,0) + Measure.dirac (-1,0) + Measure.dirac (0,1) + Measure.dirac (0,-1)) := by
  unfold stepLaw ProbabilityTheory.cond
  rw [count_moves]
  congr 1
  apply Measure.ext_of_singleton
  intro z
  rw [Measure.restrict_apply (measurableSet_singleton _)]
  by_cases h : z ∈ steps
  · have he : {z} ∩ steps = {z} := Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr h)
    rw [he, Measure.count_singleton]
    simp only [steps, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl <;> norm_num [Measure.add_apply, Measure.dirac_apply_of_mem, Measure.dirac_apply']
  · have he : {z} ∩ steps = ∅ := Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_left.mpr h)
    rw [he, measure_empty]
    simp only [steps, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    simp [Measure.add_apply, Measure.dirac_apply', eq_comm, h.1, h.2.1, h.2.2.1, h.2.2.2]

private abbrev paths (m : ℕ) := Fin m → Site
private abbrev pathsLaw (m : ℕ) : Measure (paths m) := Measure.pi fun _ => stepLaw

private lemma step_prod (m : ℕ) (s : Set (Site × paths m)) (hs : MeasurableSet s) :
    ((stepLaw.prod (pathsLaw m)) s).toReal =
    (((pathsLaw m) (Prod.mk (1,0) ⁻¹' s)).toReal + ((pathsLaw m) (Prod.mk (-1,0) ⁻¹' s)).toReal +
     ((pathsLaw m) (Prod.mk (0,1) ⁻¹' s)).toReal + ((pathsLaw m) (Prod.mk (0,-1) ⁻¹' s)).toReal) / 4 := by
  conv_lhs => rw [stepLaw_eq, Measure.prod_smul_left]
  simp only [Measure.add_prod, Measure.dirac_prod, Measure.smul_apply, Measure.add_apply,
    Measure.map_apply measurable_prodMk_left hs, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  simp [ENNReal.toReal_add, measure_ne_top]
  ring

private def latticeEnergy (z : Site) := energy z.1 z.2

private lemma latticeEnergy_eq (z : Site) : latticeEnergy z = energy z.1 z.2 := rfl

private def hit (r R : ℝ) : (m : ℕ) → Site → Set (paths m)
  | 0, z => {_w | R^2 ≤ latticeEnergy z}
  | m+1, z => {w | R^2 ≤ latticeEnergy z ∨
      (r^2 < latticeEnergy z ∧ (fun i => w i.succ) ∈ hit r R m (z + w 0))}

private lemma hit_mass (r R : ℝ) (m : ℕ) (z : Site) :
    ((pathsLaw m) (hit r R m z)).toReal = cross r R 0 m z.1 z.2 := by
  classical
  induction m generalizing z with
  | zero =>
    by_cases ho : R^2 ≤ latticeEnergy z <;> by_cases hi : latticeEnergy z ≤ r^2 <;>
      simp [hit, cross, ← latticeEnergy_eq z, ho, hi]
  | succ m ih =>
    by_cases ho : R^2 ≤ latticeEnergy z
    · simp [hit, cross, ← latticeEnergy_eq z, ho]
    by_cases hi : latticeEnergy z ≤ r^2
    · simp [hit, cross, ← latticeEnergy_eq z, ho, hi, not_lt_of_ge hi]
    let s : Set (Site × paths m) := {p | p.2 ∈ hit r R m (z+p.1)}
    have hs : MeasurableSet s := (Set.to_countable s).measurableSet
    have pre : hit r R (m+1) z = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Site) 0) ⁻¹' s := by
      ext w
      simp [hit, ho, lt_of_not_ge hi, s, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
      rfl
    rw [pre, (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => stepLaw) 0).measure_preimage hs.nullMeasurableSet, step_prod m s hs]
    change (((pathsLaw m) (hit r R m (z+(1,0)))).toReal + ((pathsLaw m) (hit r R m (z+(-1,0)))).toReal +
        ((pathsLaw m) (hit r R m (z+(0,1)))).toReal + ((pathsLaw m) (hit r R m (z+(0,-1)))).toReal) / 4 = _
    simp [ih, cross, ← latticeEnergy_eq z, ho, hi, avg, sub_eq_add_neg]

private abbrev coord (k : ℕ) (w : ℕ → Site) := w k
private abbrev μ := Measure.infinitePi (fun _ : ℕ => stepLaw)

private def hitBy (r R : ℝ) (z : Site) (m : ℕ) : Set (ℕ → Site) :=
  {w | ∃ k ≤ m, R^2 ≤ latticeEnergy (z + position coord k w) ∧
       ∀ j < k, r^2 < latticeEnergy (z + position coord j w)}

private lemma hit_pre (r R : ℝ) (m : ℕ) (z : Site) :
    hitBy r R z m = (fun (w : ℕ → Site) (i : Fin m) => w i) ⁻¹' hit r R m z := by
  induction m generalizing z with
  | zero =>
    ext w
    simp [hitBy, hit, position_zero]
  | succ m ih =>
    ext w
    let tail := fun k : ℕ => w (k+1)
    have shift (k : ℕ) : z + position coord (k+1) w = z + w 0 + position coord k tail := by
      simp only [position, coord, tail, Finset.sum_range_succ' w k]
      abel
    have ht := Set.ext_iff.mp (ih (z+w 0)) tail
    change (_ ↔ (fun i : Fin m => tail i) ∈ hit r R m (z+w 0)) at ht
    change _ ↔ R^2 ≤ latticeEnergy z ∨ (r^2 < latticeEnergy z ∧
      (fun i : Fin m => tail i) ∈ hit r R m (z+w 0))
    rw [← ht]
    constructor
    · rintro ⟨(_|k), hk, ho, hi⟩
      · exact Or.inl (by simpa [position_zero] using ho)
      · right
        refine ⟨by simpa [position_zero] using hi 0 (by omega), k, by omega, ?_, ?_⟩
        · simpa only [shift] using ho
        · intro j hj
          rw [← shift]
          exact hi _ (by omega)
    · rintro (ho | ⟨hi,k,hk,ho,hprior⟩)
      · exact ⟨0, by omega, by simpa [position_zero] using ho, by omega⟩
      · refine ⟨k+1, by omega, by rw [shift]; exact ho, ?_⟩
        rintro (_|j) hj
        · simpa [position_zero] using hi
        · rw [shift]; exact hprior _ (by omega)

private lemma finite_outer_law (r R : ℝ) (z : Site) (m : ℕ) :
    μ.real (hitBy r R z m) = cross r R 0 m z.1 z.2 := by
  have hm : μ.map (fun (w : ℕ → Site) (i : Fin m) => w i) = pathsLaw m :=
    (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => stepLaw) Fin.val_injective).trans
      (Measure.infinitePi_eq_pi _)
  rw [measureReal_def, hit_pre, ← Measure.map_apply (by fun_prop) (Set.to_countable _).measurableSet, hm]
  exact hit_mass r R m z

/-- The recurrence limit is the probability of hitting the outer radius before
the closed inner disc on the canonical iid increment space. -/
theorem canonical_outer_law (r R : ℝ) (z : ℤ × ℤ) :
    ((Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond Measure.count steps))
      {w | ∃ k : ℕ, R^2 ≤ energy (z + position coord k w).1 (z + position coord k w).2 ∧
       ∀ j < k, r^2 < energy (z + position coord j w).1 (z + position coord j w).2}).toReal =
      outerFirst r R z.1 z.2 := by
  have mono : Monotone (hitBy r R z) := by
    intro m n h w
    rintro ⟨k,hk,ho,hi⟩
    exact ⟨k,hk.trans h,ho,hi⟩
  have hm := ENNReal.tendsto_toReal (measure_ne_top μ (⋃ m, hitBy r R z m)) |>.comp
    (tendsto_measure_iUnion_atTop (μ := μ) mono)
  have hc := cross_limit r R z.1 z.2
  have eq := tendsto_nhds_unique (hm.congr (fun m => finite_outer_law r R z m)) hc
  convert eq using 3
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, hitBy]
  change (∃ k, _ ∧ _) ↔ (∃ m k, k ≤ m ∧ _ ∧ _)
  constructor
  · rintro ⟨k,ho,hi⟩
    exact ⟨k,k,le_rfl,ho,hi⟩
  · rintro ⟨_,k,_,ho,hi⟩
    exact ⟨k,ho,hi⟩
end
end LatticeAnnulus

namespace AnnulusScale
open Filter
open scoped Topology
noncomputable section

def L (n : ℕ) := Real.log n
def quota (n : ℕ) := L n ^ 2 / Real.log (L n)
def launch (n : ℕ) := n * L n ^ 3
def far (a : ℝ) (n : ℕ) := Real.exp (a / 2 * L n ^ 2)
def radius (a : ℝ) (n : ℕ) : ℝ := ⌊far a n⌋₊

private lemma L_top : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
private lemma logL_top : Tendsto (fun n => Real.log (L n)) atTop atTop := Real.tendsto_log_atTop.comp L_top
private lemma far_top {a : ℝ} (ha : 0 < a) : Tendsto (far a) atTop atTop := by
  exact Real.tendsto_exp_atTop.comp ((L_top.atTop_mul_atTop₀ L_top).const_mul_atTop (show 0 < a/2 by positivity)) |>.congr
    (fun n => by simp [far, pow_two])

private lemma far_sq (a : ℝ) (n : ℕ) : far a n ^ 2 = Real.exp (a * L n ^ 2) := by
  rw [far, pow_two, ← Real.exp_add]
  congr 1
  ring

private lemma scaled_log_ratio {a cA cB cC : ℝ} (ha : 0 < a) (hA : 0 < cA) (hB : 0 < cB)
    (hC : 0 < cC) (A B C : ℕ → ℝ)
    (aLim : Tendsto (fun n => A n / launch n ^ 2) atTop (𝓝 cA))
    (bLim : Tendsto (fun n => B n / (n : ℝ)^2) atTop (𝓝 cB))
    (cLim : Tendsto (fun n => C n / far a n ^ 2) atTop (𝓝 cC)) :
    Tendsto (fun n => quota n * ((Real.log (A n) - Real.log (B n)) /
      (Real.log (C n) - Real.log (B n)))) atTop (𝓝 (6/a)) := by
  let α := fun n => Real.log (A n / launch n ^ 2)
  let β := fun n : ℕ => Real.log (B n / (n : ℝ)^2)
  let γ := fun n => Real.log (C n / far a n ^ 2)
  have hα : Tendsto α atTop (𝓝 (Real.log cA)) := aLim.log hA.ne'
  have hβ : Tendsto β atTop (𝓝 (Real.log cB)) := bLim.log hB.ne'
  have hγ : Tendsto γ atTop (𝓝 (Real.log cC)) := cLim.log hC.ne'
  have hL2 : Tendsto (fun n => L n^2) atTop atTop := by simpa [pow_two] using L_top.atTop_mul_atTop₀ L_top
  have num : Tendsto (fun n => 6 + (α n - β n) / Real.log (L n)) atTop (𝓝 6) := by
    simpa using (tendsto_const_nhds (x := (6:ℝ))).add ((hα.sub hβ).div_atTop logL_top)
  have den : Tendsto (fun n => a - 2 / L n + (γ n - β n) / L n^2) atTop (𝓝 a) := by
    simpa using ((tendsto_const_nhds (x := a)).sub ((tendsto_const_nhds (x := (2:ℝ))).div_atTop L_top)).add
      ((hγ.sub hβ).div_atTop hL2)
  apply (num.div den ha.ne').congr'
  filter_upwards [aLim.eventually (lt_mem_nhds hA), bLim.eventually (lt_mem_nhds hB),
    cLim.eventually (lt_mem_nhds hC), L_top.eventually_gt_atTop 1, eventually_ge_atTop 1] with n h1 h2 h3 hL hn
  have npos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have lpos : 0 < L n := by linarith
  have lp : 0 < launch n := by unfold launch; positivity
  have fp : 0 < far a n := Real.exp_pos _
  have h1' : A n ≠ 0 := (div_pos_iff.mp h1).elim (fun h => h.1.ne') (fun h => False.elim (not_lt_of_ge (sq_nonneg _) h.2))
  have h2' : B n ≠ 0 := (div_pos_iff.mp h2).elim (fun h => h.1.ne') (fun h => False.elim (not_lt_of_ge (sq_nonneg _) h.2))
  have h3' : C n ≠ 0 := (div_pos_iff.mp h3).elim (fun h => h.1.ne') (fun h => False.elim (not_lt_of_ge (sq_nonneg _) h.2))
  have loglp := (Real.log_pos hL).ne'
  have logA : Real.log (A n) = α n + 2*L n + 6*Real.log (L n) := by
    dsimp [α]
    rw [Real.log_div h1' (by positivity), Real.log_pow, launch, Real.log_mul npos.ne' (pow_ne_zero _ lpos.ne'),
      Real.log_pow]
    unfold L; ring
  have logB : Real.log (B n) = β n + 2*L n := by
    dsimp [β]
    rw [Real.log_div h2' (by positivity), Real.log_pow]
    unfold L; ring
  have logC : Real.log (C n) = γ n + a*L n^2 := by
    dsimp [γ]
    rw [Real.log_div h3' (by positivity), far_sq, Real.log_exp]
    ring
  simp only [Pi.div_apply]
  rw [logA, logB, logC]
  unfold quota
  have hden : a - 2/L n + (γ n - β n)/L n^2 =
      ((γ n + a*L n^2) - (β n + 2*L n))/L n^2 := by field_simp; ring
  rw [hden]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp [lpos.ne', loglp]; ring

private lemma launch_top : Tendsto launch atTop atTop := by
  unfold launch
  simpa only [pow_succ, pow_zero, one_mul] using
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_atTop₀ ((L_top.atTop_mul_atTop₀ L_top).atTop_mul_atTop₀ L_top)

private lemma shifted_square {f g : ℕ → ℝ} {c : ℝ} (hf : Tendsto (fun n => f n / g n) atTop (𝓝 c))
    (hg : Tendsto g atTop atTop) (s d : ℝ) :
    Tendsto (fun n => ((f n+s)^2+d)/g n^2) atTop (𝓝 (c^2)) := by
  have hg2 : Tendsto (fun n => g n^2) atTop atTop := by simpa [pow_two] using hg.atTop_mul_atTop₀ hg
  have h := ((hf.add ((tendsto_const_nhds (x := s)).div_atTop hg)).pow 2).add
    ((tendsto_const_nhds (x := d)).div_atTop hg2)
  simp only [add_zero] at h
  apply h.congr
  intro n
  simp only [add_div]
  ring

private lemma inner_norm (s d : ℝ) : Tendsto (fun n : ℕ => ((2*n+s)^2+d)/(n:ℝ)^2) atTop (𝓝 4) := by
  have h : Tendsto (fun n : ℕ => (2*(n:ℝ))/n) atTop (𝓝 2) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  convert shifted_square h tendsto_natCast_atTop_atTop s d using 2; norm_num

private lemma outer_norm {a : ℝ} (ha : 0 < a) (s d : ℝ) :
    Tendsto (fun n => ((radius a n + s)^2+d)/far a n^2) atTop (𝓝 1) := by
  have h := tendsto_nat_floor_div_atTop.comp (far_top ha)
  simpa using shifted_square (f := radius a) (g := far a) h (far_top ha) s d

private lemma shell_energy_norm {E : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, launch n ^ 2 ≤ E n ∧ E n ≤ (launch n + 1)^2) (d : ℝ) :
    Tendsto (fun n => (E n + d) / launch n^2) atTop (𝓝 1) := by
  have self : Tendsto (fun n => launch n / launch n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [launch_top.eventually_gt_atTop 0] with n hn
    simp [hn.ne']
  have h1 := shifted_square self launch_top 0 d
  have h2 := shifted_square self launch_top 1 d
  simp only [add_zero, one_pow] at h1 h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
  · filter_upwards [h] with n hn
    gcongr; exact hn.1
  · filter_upwards [h] with n hn
    gcongr; exact hn.2

/-- The three excursion radii are eventually strictly separated, even after
rounding and a unit overshoot at the launch shell. -/
theorem nested_radii {a : ℝ} (ha : 0 < a) : ∀ᶠ (n : ℕ) in atTop,
    2 < 2*(n:ℝ) ∧ 2*(n:ℝ) < launch n ∧ launch n+1 < radius a n ∧ 0 ≤ quota n := by
  filter_upwards [L_top.eventually_ge_atTop (10/a), L_top.eventually_ge_atTop 2,
    eventually_ge_atTop 3] with n hL h2 hn3
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn3
  have hnpos : (0:ℝ) < n := by linarith
  have hpow : (n:ℝ)^5 ≤ far a n := by
    rw [show (n:ℝ)^5 = Real.exp (5*L n) by
      simpa [Real.log_pow, L] using (Real.exp_log (pow_pos hnpos 5)).symm]
    apply Real.exp_le_exp.mpr
    have hh := (div_le_iff₀ ha).mp hL
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ L n by linarith)]
  have hrad : (n:ℝ)^5 ≤ radius a n := by
    have hh : n^5 ≤ ⌊far a n⌋₊ := Nat.le_floor (by exact_mod_cast hpow)
    unfold radius
    exact_mod_cast hh
  have hlaunch : 2*(n:ℝ) < launch n := by
    unfold launch
    have hcube : 2 < L n^3 := by nlinarith [mul_nonneg (show 0 ≤ L n-2 by linarith) (sq_nonneg (L n)), sq_nonneg (L n-2)]
    nlinarith [mul_pos hnpos (sub_pos.mpr hcube)]
  have hsmall : launch n ≤ (n:ℝ)^4 := by
    calc
      launch n ≤ (n:ℝ) * n^3 := by unfold launch; gcongr; exact Real.log_le_self hnpos.le
      _ = (n:ℝ)^4 := by ring
  have h4 : 1 ≤ (n:ℝ)^4 := one_le_pow₀ (by linarith)
  have hbig : (n:ℝ)^4 + 1 < (n:ℝ)^5 := by
    rw [pow_succ _ 4]
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) (show 0 ≤ (n:ℝ)^4 by positivity)]
  exact ⟨by linarith, hlaunch, by linarith, div_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith))⟩

/-- At the radii used in the planar cover-time theorem, the escape probability
per excursion is asymptotic to (6/a) log log n / (log n)², uniformly in the
sense that the starting site may be any sequence in the unit boundary shell. -/
theorem one_excursion {a : ℝ} (ha : 0 < a) (x y : ℕ → ℝ)
    (shell : ∀ᶠ n in atTop, launch n^2 ≤ LatticeAnnulus.energy (x n) (y n) ∧
      LatticeAnnulus.energy (x n) (y n) ≤ (launch n+1)^2) :
    Tendsto (fun n : ℕ => quota n * LatticeAnnulus.outerFirst (2*n) (radius a n) (x n) (y n))
      atTop (𝓝 (6/a)) := by
  let E := fun n => LatticeAnnulus.energy (x n) (y n)
  have lower := scaled_log_ratio ha (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 4)
    (by norm_num : (0:ℝ) < 1) (fun n => E n + 1) (fun n : ℕ => (2*(n:ℝ))^2+1)
      (fun n => (radius a n+1)^2+1) (shell_energy_norm shell 1)
      (by simpa using inner_norm 0 1) (outer_norm ha 1 1)
  have upper := scaled_log_ratio ha (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 4)
    (by norm_num : (0:ℝ) < 1) (fun n => E n - 1) (fun n : ℕ => (2*(n:ℝ)-1)^2-1)
      (fun n => (radius a n)^2-1) (by simpa [sub_eq_add_neg] using shell_energy_norm shell (-1))
      (by simpa [sub_eq_add_neg] using inner_norm (-1) (-1))
      (by simpa [sub_eq_add_neg] using outer_norm ha 0 (-1))
  have bounds : ∀ᶠ (n : ℕ) in atTop, 2 < 2*(n:ℝ) ∧ 2*(n:ℝ) < radius a n ∧
      (2*(n:ℝ)-1)^2 ≤ E n ∧ E n ≤ (radius a n+1)^2 ∧ 0 ≤ quota n := by
    filter_upwards [shell, nested_radii ha] with n hn ⟨hr,hs,hR,hq⟩
    exact ⟨hr,by linarith,
      le_trans (by apply pow_le_pow_left₀ (by linarith) (by linarith)) hn.1,
      hn.2.trans (by apply pow_le_pow_left₀ (by linarith) (by linarith)), hq⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards [bounds] with n ⟨hr,hR,hx,hX,hq⟩
    exact mul_le_mul_of_nonneg_left (LatticeAnnulus.annulus_hitting_bounds hr hR hx hX).1 hq
  · filter_upwards [bounds] with n ⟨hr,hR,hx,hX,hq⟩
    exact mul_le_mul_of_nonneg_left (LatticeAnnulus.annulus_hitting_bounds hr hR hx hX).2 hq

end
end AnnulusScale

namespace ExcursionCount
open Filter AnnulusScale LatticeAnnulus
open scoped Topology
noncomputable section

def shell (n : ℕ) (z : ℝ × ℝ) :=
  launch n^2 ≤ energy z.1 z.2 ∧ energy z.1 z.2 ≤ (launch n+1)^2

def hazard (a : ℝ) (n : ℕ) (z : ℝ × ℝ) := outerFirst (2*n) (radius a n) z.1 z.2

theorem uniform_hazard {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z, shell n z → |quota n * hazard a n z - 6/a| < ε := by
  classical
  let bad (n : ℕ) (z : ℝ × ℝ) := ε ≤ |quota n * hazard a n z - 6/a|
  have pick (n : ℕ) : ∃ z, shell n z ∧ ((∃ w, shell n w ∧ bad n w) → bad n z) := by
    by_cases h : ∃ w, shell n w ∧ bad n w
    · obtain ⟨w,hw,hb⟩ := h
      exact ⟨w,hw,fun _ => hb⟩
    · have hl : 0 ≤ launch n := by
        cases n with
        | zero => simp [launch, L]
        | succ n =>
          have hn : (1:ℝ) ≤ (n.succ:ℝ) := by exact_mod_cast Nat.succ_pos n
          exact mul_nonneg (by positivity) (pow_nonneg (Real.log_nonneg hn) _)
      refine ⟨(launch n,0), ?_, fun hh => False.elim (h hh)⟩
      simp only [shell, energy, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, le_refl, true_and]
      nlinarith
  choose z hz using pick
  have ht := one_excursion ha (fun n => (z n).1) (fun n => (z n).2) (Eventually.of_forall fun n => (hz n).1)
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with n hn
  intro w hw
  by_contra! hb
  exact (not_le_of_gt (by simpa [Real.dist_eq, hazard] using hn)) ((hz n).2 ⟨w,hw,hb⟩)

theorem quota_top : Tendsto quota atTop atTop := by
  have ht : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop_mono' _ _ ht
  filter_upwards [ht.eventually_gt_atTop 1] with n hn
  apply (le_div_iff₀ (Real.log_pos hn)).mpr
  simpa [sq] using mul_le_mul_of_nonneg_left (Real.log_le_self (by linarith : 0 ≤ L n)) (by linarith : 0 ≤ L n)

/-- Limiting survival for the rounded number of excursions and a per-excursion
failure bound d / quota. The power is an ordinary natural-number power. -/
theorem geometric_limit {c : ℝ} (hc : 0 < c) (d : ℝ) :
    Tendsto (fun n => (1 - d/quota n)^⌊c*quota n⌋₊) atTop (𝓝 (Real.exp (-d*c))) := by
  have hbase := (Real.tendsto_one_add_div_rpow_exp (-d)).comp quota_top
  have hnorm := tendsto_nat_floor_div_atTop.comp (quota_top.const_mul_atTop hc)
  have hcount : Tendsto (fun n => (⌊c*quota n⌋₊ : ℝ)/quota n) atTop (𝓝 c) := by
    apply (show Tendsto _ _ (𝓝 c) from by simpa using (tendsto_const_nhds (x := c)).mul hnorm).congr'
    filter_upwards [quota_top.eventually_gt_atTop 0] with n hq
    change c * ((⌊c*quota n⌋₊ : ℝ)/(c*quota n)) = _
    field_simp
  have lim := hbase.rpow hcount (Or.inl (Real.exp_pos _).ne')
  rw [← Real.exp_mul] at lim
  apply lim.congr'
  filter_upwards [quota_top.eventually_gt_atTop (max d 0)] with n hq
  have h0 := (le_max_right d 0).trans_lt hq
  have hd := (le_max_left d 0).trans_lt hq
  have hbase0 : 0 ≤ 1 + -d/quota n := by
    rw [neg_div]; linarith [(div_lt_one h0).mpr hd]
  change ((1 + -d/quota n) ^ (quota n) : ℝ) ^ ((⌊c*quota n⌋₊ : ℝ) / quota n) = _
  rw [← Real.rpow_mul hbase0, mul_div_cancel₀ _ h0.ne', Real.rpow_natCast]
  simp [sub_eq_add_neg, neg_div]

end
end ExcursionCount

namespace PlanarExcursion
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
abbrev Site := ℤ × ℤ
abbrev Path := ℕ → Site
abbrev stepLaw : Measure Site := cond Measure.count Erdos1165.steps
abbrev μ : Measure Path := Measure.infinitePi (fun _ : ℕ => stepLaw)
private abbrev moves : Finset Site := {(1,0),(-1,0),(0,1),(0,-1)}
private lemma coe_moves : (↑moves : Set Site) = Erdos1165.steps := by simp [moves, Erdos1165.steps]
private lemma count_steps : Measure.count Erdos1165.steps = 4 := by
  rw [← coe_moves, Measure.count_apply_finset]
  have h : moves.card = 4 := by decide
  simp [h]
instance : IsProbabilityMeasure stepLaw :=
  cond_isProbabilityMeasure_of_finite (by rw [count_steps]; norm_num) (by rw [count_steps]; norm_num)

def S (z : Site) (k : ℕ) (w : Path) := z + Erdos1165.position (fun i (v : Path) => v i) k w
def E (z : Site) := LatticeAnnulus.energy z.1 z.2

lemma restart (z : Site) (m j : ℕ) (w : Path) :
    S z (m+j) w = S (S z m w) j (WalkRestart.future m w) := by
  simp [S, Erdos1165.position, WalkRestart.future, Finset.sum_range_add, add_assoc]

private lemma east_mass : stepLaw {(1,0)} = (4:ℝ≥0∞)⁻¹ := by
  rw [ProbabilityTheory.cond_apply' (measurableSet_singleton _), count_steps]
  have h : (1,0) ∈ Erdos1165.steps := by simp [Erdos1165.steps]
  rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h), Measure.count_singleton, mul_one]

private lemma ae_east_block (d : ℕ) : ∀ᵐ w ∂μ, ∃ k : ℕ, ∀ i : Fin d, w (k+i) = (1,0) := by
  let east : Fin d → Site := fun _ => (1,0)
  have hmap : μ.map (WalkRestart.past (α := Site) d) = Measure.pi (fun _ : Fin d => stepLaw) :=
    (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => stepLaw) Fin.val_injective).trans
      (Measure.infinitePi_eq_pi _)
  have hpos : 0 < μ.real (WalkRestart.past d ⁻¹' {east}) := by
    rw [measureReal_def, ← Measure.map_apply (by unfold WalkRestart.past; fun_prop) (measurableSet_singleton east),
      hmap, Measure.pi_singleton]
    simp [east, east_mass]
  filter_upwards [WalkRestart.ae_block_occurs stepLaw d {east} (measurableSet_singleton _) hpos] with w hw
  obtain ⟨k,hk⟩ := hw
  exact ⟨k, fun i => congrFun (show (fun i : Fin d => w (k+i)) = east from hk) i⟩

/-- Almost surely the walk eventually leaves any fixed disc from any starting site. -/
theorem ae_reaches (z : Site) (R : ℝ) (hR : 0 ≤ R) :
    ∀ᵐ w ∂μ, ∃ k, R^2 ≤ E (S z k w) := by
  obtain ⟨d,hd⟩ := exists_nat_gt (2*R)
  filter_upwards [ae_east_block d] with w hw
  obtain ⟨k,hk⟩ := hw
  by_contra! hb
  have bound (j : ℕ) : |((S z j w).1 : ℝ)| < R := by
    have h := hb j
    unfold E LatticeAnnulus.energy at h
    apply (sq_lt_sq₀ (abs_nonneg _) hR).mp
    rw [sq_abs]
    linarith [sq_nonneg ((S z j w).2 : ℝ)]
  have hsum : S z (k+d) w = S z k w + d • ((1,0) : Site) := by
    rw [restart, S, Erdos1165.position]
    congr 1
    calc
      _ = ∑ _i ∈ Finset.range d, ((1,0) : Site) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hk ⟨i,Finset.mem_range.mp hi⟩
      _ = _ := by simp
  have hfirst := congrArg Prod.fst hsum
  simp at hfirst
  have hdiff : ((S z (k+d) w).1 : ℝ) = (S z k w).1 + (d : ℝ) := by exact_mod_cast hfirst
  have h1 := abs_lt.mp (bound k)
  have h2 := abs_lt.mp (bound (k+d))
  linarith

/-- Every increment of the canonical walk is a unit step, simultaneously almost surely. -/
theorem ae_steps : ∀ᵐ w ∂μ, ∀ k, w k ∈ Erdos1165.steps := by
  rw [ae_all_iff]
  intro k
  have hm : μ.map (fun w : Path => w k) = stepLaw := Measure.infinitePi_map_eval _ _
  rw [← ae_map_iff (measurable_pi_apply k).aemeasurable (by measurability), hm]
  rw [ae_iff]
  have hs : MeasurableSet Erdos1165.steps := (Set.to_countable _).measurableSet
  rw [cond_apply hs, show Erdos1165.steps ∩ {x | ¬ x ∈ Erdos1165.steps} = ∅ from Set.inter_compl_self _, measure_empty, mul_zero]

private lemma ae_future_reaches (s : ℝ) (hs : 0 ≤ s) :
    ∀ᵐ w ∂μ, ∀ (j : ℕ) (p : Site), ∃ k, s^2 ≤ E (S p k (WalkRestart.future j w)) := by
  rw [ae_all_iff]
  intro j
  rw [ae_all_iff]
  intro p
  have hm : MeasurePreserving (WalkRestart.future (α := Site) j) μ μ :=
    ⟨by unfold WalkRestart.future; fun_prop,
     Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => stepLaw)
       (f := fun i => j+i) (fun _ _ h => Nat.add_left_cancel h)⟩
  exact hm.quasiMeasurePreserving.ae (ae_reaches p s hs)

def inward (r R : ℝ) (z : Site) (w : Path) (j : ℕ) :=
  E (S z j w) ≤ r^2 ∧ ∀ i < j, r^2 < E (S z i w) ∧ E (S z i w) < R^2

def escaped (r R : ℝ) (z : Site) : Set Path :=
  {w | ∃ k, R^2 ≤ E (S z k w) ∧ ∀ j < k, r^2 < E (S z j w)}

def completedAt (r s R : ℝ) (z : Site) (w : Path) (k : ℕ) :=
  ∃ j ≤ k, inward r R z w j ∧ s^2 ≤ E (S z k w) ∧
    ∀ i, j ≤ i → i < k → E (S z i w) < s^2

private lemma inward_unique {r R : ℝ} {z : Site} {w : Path} {j k : ℕ}
    (hj : inward r R z w j) (hk : inward r R z w k) : j = k := by
  rcases lt_trichotomy j k with h | h | h
  · exact False.elim ((not_lt_of_ge hj.1) (hk.2 _ h).1)
  · exact h
  · exact False.elim ((not_lt_of_ge hk.1) (hj.2 _ h).1)

lemma completion_unique {r s R : ℝ} {z : Site} {w : Path} {j k : ℕ}
    (hj : completedAt r s R z w j) (hk : completedAt r s R z w k) : j = k := by
  obtain ⟨i,hij,hi,hsj,hfirstj⟩ := hj
  obtain ⟨i',hik,hi',hsk,hfirstk⟩ := hk
  obtain rfl := inward_unique hi hi'
  rcases lt_trichotomy j k with h | h | h
  · exact False.elim ((not_lt_of_ge hsj) (hfirstk j hij h))
  · exact h
  · exact False.elim ((not_lt_of_ge hsk) (hfirstj k hik h))

private lemma completion_iff_return {r s R : ℝ} {z : Site} {w : Path}
    (hsep : r^2 < R^2) (hout : ∃ k, R^2 ≤ E (S z k w))
    (hfuture : ∀ (j : ℕ) (p : Site), ∃ k, s^2 ≤ E (S p k (WalkRestart.future j w))) :
    (∃ k, completedAt r s R z w k) ↔ w ∉ escaped r R z := by
  classical
  constructor
  · rintro ⟨k,j,hjk,hinner,_⟩ ⟨i,hout,hbefore⟩
    rcases lt_trichotomy i j with h | rfl | h
    · exact (not_lt_of_ge hout) (hinner.2 _ h).2
    · exact (not_lt_of_ge (hout.trans hinner.1)) hsep
    · exact (not_lt_of_ge hinner.1) (hbefore _ h)
  · intro hesc
    have has : ∃ j, E (S z j w) ≤ r^2 ∨ R^2 ≤ E (S z j w) :=
      hout.imp (fun _ h => Or.inr h)
    let j := Nat.find has
    have before (i : ℕ) (hij : i < j) : r^2 < E (S z i w) ∧ E (S z i w) < R^2 := by
      have hh := Nat.find_min has hij
      push Not at hh
      exact hh
    have hg : inward r R z w j := by
      refine ⟨?_, before⟩
      rcases Nat.find_spec has with h | h
      · exact h
      · exact False.elim (hesc ⟨j,h,fun i hi => (before i hi).1⟩)
    have hh : ∃ k, j ≤ k ∧ s^2 ≤ E (S z k w) := by
      obtain ⟨k,hk⟩ := hfuture j (S z j w)
      exact ⟨j+k, by omega, by rw [restart]; exact hk⟩
    let k := Nat.find hh
    obtain ⟨hjk,hsk⟩ := Nat.find_spec hh
    refine ⟨k,j,hjk,hg,hsk,fun i hji hik => ?_⟩
    exact lt_of_not_ge (fun hi => Nat.find_min hh hik ⟨hji,hi⟩)

theorem shell_of_completed {r s R : ℝ} {z : Site} {w : Path} {k : ℕ}
    (hr : 0 ≤ r) (hrs : r < s) (hsteps : ∀ i, w i ∈ Erdos1165.steps)
    (hc : completedAt r s R z w k) : s^2 ≤ E (S z k w) ∧ E (S z k w) ≤ (s+1)^2 := by
  obtain ⟨j,hjk,hin,hout,hfirst⟩ := hc
  refine ⟨hout,?_⟩
  have hjlt : j < k := by
    rcases hjk.lt_or_eq with h | rfl
    · exact h
    · have hh := hin.1
      nlinarith [mul_pos (sub_pos.mpr hrs) (by linarith : 0 < s+r)]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hi := hfirst i (by omega) (by omega)
  have hs : 0 ≤ s := hr.trans hrs.le
  have hmove : S z (i+1) w = S z i w + w i := by
    simp [S, Erdos1165.position_succ, add_assoc]
  rw [hmove]
  let x : ℝ := (S z i w).1
  let y : ℝ := (S z i w).2
  change x^2+y^2 < s^2 at hi
  have hxb : |x| ≤ s := (sq_le_sq₀ (abs_nonneg x) hs).mp (by rw [sq_abs]; linarith [sq_nonneg y])
  have hyb : |y| ≤ s := (sq_le_sq₀ (abs_nonneg y) hs).mp (by rw [sq_abs]; linarith [sq_nonneg x])
  rw [abs_le] at hxb hyb
  have hh := hsteps i
  simp only [Erdos1165.steps, Set.mem_insert_iff, Set.mem_singleton_iff] at hh
  rcases hh with hh | hh | hh | hh <;> rw [hh] <;> simp [E, LatticeAnnulus.energy]
    <;> dsimp [x,y] at * <;> nlinarith

def extend {m : ℕ} (v : Fin m → Site) : Path :=
  fun i => if hi : i < m then v ⟨i,hi⟩ else 0

theorem prefix_position (z : Site) (w : Path) {k m : ℕ} (hk : k ≤ m) :
    S z k (extend (WalkRestart.past m w)) = S z k w := by
  unfold S Erdos1165.position
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp [extend, WalkRestart.past, (Finset.mem_range.mp hi).trans_le hk]

private lemma completion_congr {r s R : ℝ} {z : Site} {w v : Path} {k : ℕ}
    (ha : ∀ i ≤ k, S z i w = S z i v) (hw : completedAt r s R z w k) :
    completedAt r s R z v k := by
  obtain ⟨j,hj,hi,hout,hfirst⟩ := hw
  refine ⟨j,hj,⟨?_,?_⟩,?_,?_⟩
  · rw [← ha j hj]; exact hi.1
  · intro i hij
    rw [← ha i (by omega)]; exact hi.2 i hij
  · rw [← ha k le_rfl]; exact hout
  · intro i hji hik
    rw [← ha i (by omega)]; exact hfirst i hji hik

def onShell (s : ℝ) (p : Site) := s^2 ≤ E p ∧ E p ≤ (s+1)^2

private def segment (r s R : ℝ) (z : Site) (i : ℕ × Site) : Set (Fin i.1 → Site) :=
  {v | completedAt r s R z (extend v) i.1 ∧ S z i.1 (extend v) = i.2 ∧ onShell s i.2}

private lemma segment_iff {r s R : ℝ} {z : Site} {w : Path} {i : ℕ × Site} :
    w ∈ WalkRestart.past i.1 ⁻¹' segment r s R z i ↔
      completedAt r s R z w i.1 ∧ S z i.1 w = i.2 ∧ onShell s i.2 := by
  change (_ ∧ _ ∧ _) ↔ _
  rw [prefix_position z w le_rfl]
  constructor
  · rintro ⟨h,he,hs⟩
    exact ⟨completion_congr (fun j hj => prefix_position z w hj) h,he,hs⟩
  · rintro ⟨h,he,hs⟩
    exact ⟨completion_congr (fun j hj => (prefix_position z w hj).symm) h,he,hs⟩

private lemma segments_disjoint (r s R : ℝ) (z : Site) : Pairwise (fun i j : ℕ × Site =>
    Disjoint (WalkRestart.past i.1 ⁻¹' segment r s R z i) (WalkRestart.past j.1 ⁻¹' segment r s R z j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro w hi hj
  obtain ⟨hc,he,_⟩ := segment_iff.mp hi
  obtain ⟨hc',he',_⟩ := segment_iff.mp hj
  have ht := completion_unique hc hc'
  exact hij (Prod.ext ht (he.symm.trans ((congrArg (fun k => S z k w) ht).trans he')))

private lemma completes_ae {r s R : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hsR : s < R) (z : Site) :
    (⋃ i : ℕ × Site, WalkRestart.past i.1 ⁻¹' segment r s R z i) =ᵐ[μ] (escaped r R z)ᶜ := by
  apply eventuallyEq_set.mpr
  filter_upwards [ae_steps, ae_reaches z R (by linarith), ae_future_reaches s (by linarith)] with w hw hreach hf
  have hh := completion_iff_return (z := z) (w := w) (s := s)
    (show r^2 < R^2 by nlinarith [mul_pos (show 0 < R-r by linarith) (show 0 < R+r by linarith)]) hreach hf
  change (_ ↔ w ∉ escaped r R z)
  rw [← hh, Set.mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i.1,(segment_iff.mp hi).1⟩
  · rintro ⟨k,hk⟩
    exact ⟨(k,S z k w),segment_iff.mpr ⟨hk,rfl,shell_of_completed hr hrs hw hk⟩⟩

private lemma measurable_escape (r R : ℝ) (z : Site) : MeasurableSet (escaped r R z) := by
  have he (k : ℕ) : Measurable (fun w => E (S z k w)) := by
    apply (measurable_of_countable (f := E)).comp
    unfold S Erdos1165.position
    fun_prop
  unfold escaped
  simp only [Set.ofPred_exists, Set.ofPred_forall, Set.ofPred_and]
  measurability

private lemma mass_eq_return {r s R : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hsR : s < R) (z : Site) :
    (∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' segment r s R z i)) =
      ENNReal.ofReal (1 - LatticeAnnulus.outerFirst r R z.1 z.2) := by
  rw [← measure_iUnion (segments_disjoint r s R z)
    (fun i => (Set.to_countable _).measurableSet.preimage (by unfold WalkRestart.past; fun_prop))]
  rw [measure_congr (completes_ae hr hrs hsR z)]
  have he : μ.real (escaped r R z) = LatticeAnnulus.outerFirst r R z.1 z.2 :=
    LatticeAnnulus.canonical_outer_law r R z
  rw [← he, ← probReal_univ (μ := μ), ← measureReal_compl (measurable_escape r R z)]
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

/-- Paths with at least k completed returns from the shell to the inner disc
and back out to the shell before escape. -/
def rounds (r s R : ℝ) : ℕ → Site → Set Path
  | 0, _ => univ
  | k+1, z => ⋃ i : ℕ × Site, WalkRestart.past i.1 ⁻¹' segment r s R z i ∩
      WalkRestart.future i.1 ⁻¹' rounds r s R k i.2

theorem rounds_step_iff {r s R : ℝ} {z : Site} {w : Path} {k : ℕ} :
    w ∈ rounds r s R (k+1) z ↔ ∃ j, completedAt r s R z w j ∧ onShell s (S z j w) ∧
      WalkRestart.future j w ∈ rounds r s R k (S z j w) := by
  change (_ ∈ ⋃ i : ℕ × Site, _) ↔ _
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨i,hi,ht⟩
    obtain ⟨hc,he,hs⟩ := segment_iff.mp hi
    exact ⟨i.1,hc,he ▸ hs,he ▸ ht⟩
  · rintro ⟨j,hc,hs,ht⟩
    exact ⟨(j,S z j w),segment_iff.mpr ⟨hc,rfl,hs⟩,ht⟩

private lemma measurable_rounds (r s R : ℝ) (k : ℕ) (z : Site) : MeasurableSet (rounds r s R k z) := by
  induction k generalizing z with
  | zero => exact MeasurableSet.univ
  | succ k ih =>
    refine MeasurableSet.iUnion (fun i => MeasurableSet.inter ?_ ?_)
    · exact (Set.to_countable _).measurableSet.preimage (by unfold WalkRestart.past; fun_prop)
    · exact (ih _).preimage (by unfold WalkRestart.future; fun_prop)

/-- One-step survival bounds on the entire launch shell control the actual
number of completed excursions without assuming their durations independent. -/
theorem rounds_bounds {r s R p q : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hsR : s < R)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hone : ∀ z : Site, onShell s z →
      p ≤ 1 - LatticeAnnulus.outerFirst r R z.1 z.2 ∧ 1 - LatticeAnnulus.outerFirst r R z.1 z.2 ≤ q)
    (k : ℕ) (z : Site) (hz : onShell s z) :
    p^k ≤ μ.real (rounds r s R k z) ∧ μ.real (rounds r s R k z) ≤ q^k := by
  classical
  have he := WalkRestart.count_bounds stepLaw (onShell s)
    (fun (_ : Site) (i : ℕ × Site) => i.1) (fun _ (i : ℕ × Site) => i.2) (segment r s R)
    (fun _ _ => (Set.to_countable _).measurableSet) (segments_disjoint r s R)
    (rounds r s R) (measurable_rounds r s R) (fun _ => rfl) (fun _ _ => rfl)
    (by intro z i _ hi; obtain ⟨v,hv⟩ := Set.nonempty_iff_ne_empty.mpr hi; exact hv.2.2)
    (ENNReal.ofReal p) (ENNReal.ofReal q)
    (by intro z h; rw [mass_eq_return hr hrs hsR z]; exact ⟨ENNReal.ofReal_le_ofReal (hone z h).1,
      ENNReal.ofReal_le_ofReal (hone z h).2⟩) k z hz
  have hl := ENNReal.toReal_mono (measure_ne_top μ _) he.1
  have hu := ENNReal.toReal_mono (by finiteness : ENNReal.ofReal q ^ k ≠ ⊤) he.2
  simpa [measureReal_def, hp, hq] using And.intro hl hu

/-- From the origin the first outward passage reaches the launch shell with
probability one. It precedes the k return excursions in this bound. -/
theorem rounds_origin_bounds {r s R p q : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hsR : s < R)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hone : ∀ z : Site, onShell s z →
      p ≤ 1 - LatticeAnnulus.outerFirst r R z.1 z.2 ∧ 1 - LatticeAnnulus.outerFirst r R z.1 z.2 ≤ q)
    (k : ℕ) :
    p^k ≤ μ.real (rounds r s R (k+1) 0) ∧ μ.real (rounds r s R (k+1) 0) ≤ q^k := by
  have hzero : LatticeAnnulus.outerFirst r R 0 0 = 0 := by
    have hR : 0 < R^2 := sq_pos_of_pos (by linarith)
    have h (j : ℕ) : LatticeAnnulus.cross r R 0 j 0 0 = 0 := by
      cases j <;> simp [LatticeAnnulus.cross, LatticeAnnulus.energy, not_le_of_gt hR, sq_nonneg r]
    simp [LatticeAnnulus.outerFirst, h]
  have total := mass_eq_return hr hrs hsR (0 : Site)
  simp [hzero] at total
  have bound := WalkRestart.after_stopping_bounds stepLaw (fun i : ℕ × Site => i.1)
    (segment r s R 0) (fun i : ℕ × Site => rounds r s R k i.2)
    (fun _ => (Set.to_countable _).measurableSet) (fun _ => measurable_rounds _ _ _ _ _)
    (segments_disjoint r s R 0) (ENNReal.ofReal (p^k)) (ENNReal.ofReal (q^k)) (by
      intro i hi
      obtain ⟨v,hv⟩ := Set.nonempty_iff_ne_empty.mpr hi
      have hh := rounds_bounds hr hrs hsR hp hq hone k i.2 hv.2.2
      exact ⟨(ENNReal.ofReal_le_iff_le_toReal (by finiteness)).mpr hh.1,
        (ENNReal.le_ofReal_iff_toReal_le (by finiteness) (pow_nonneg hq k)).mpr hh.2⟩)
  change (∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' segment r s R 0 i)) * _ ≤
    μ (rounds r s R (k+1) 0) ∧ μ (rounds r s R (k+1) 0) ≤
    (∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' segment r s R 0 i)) * _ at bound
  rw [total, one_mul, one_mul] at bound
  exact ⟨(ENNReal.ofReal_le_iff_le_toReal (by finiteness)).mp bound.1,
    (ENNReal.le_ofReal_iff_toReal_le (by finiteness) (pow_nonneg hq k)).mp bound.2⟩

open AnnulusScale ExcursionCount
private theorem limit_of_round_bounds {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (P : ℕ → ℝ)
    (bound : ∀ᶠ n in atTop, ∀ (p q : ℝ), 0 ≤ p → 0 ≤ q →
      (∀ z : Site, onShell (launch n) z →
        p ≤ 1 - LatticeAnnulus.outerFirst (2*n) (radius a n) z.1 z.2 ∧
        1 - LatticeAnnulus.outerFirst (2*n) (radius a n) z.1 z.2 ≤ q) →
      p^⌊c*quota n⌋₊ ≤ P n ∧ P n ≤ q^⌊c*quota n⌋₊) :
    Tendsto P atTop (𝓝 (Real.exp (-(6/a)*c))) := by
  let d := 6/a
  let F := fun h : ℝ => Real.exp (-h*c)
  have cont : ContinuousAt F d := by unfold F; fun_prop
  change Tendsto P atTop (𝓝 (F d))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp cont (ε/2) (by linarith)
  let η := δ/2
  have hη : 0 < η := by dsimp [η]; linarith
  have hclose' (s : ℝ) (hs : |s-d| = η) : |F s - F d| < ε/2 := by
    apply hclose (x := s)
    rw [Real.dist_eq, hs]; dsimp [η]; linarith
  have hlow := hclose' (d+η) (by simpa using abs_of_pos hη)
  have hhigh := hclose' (d-η) (by simp [abs_of_pos hη])
  have lower := Metric.tendsto_nhds.mp (geometric_limit hc (d+η)) (ε/2) (by linarith)
  have upper := Metric.tendsto_nhds.mp (geometric_limit hc (d-η)) (ε/2) (by linarith)
  filter_upwards [lower,upper,bound,uniform_hazard ha hη,
    quota_top.eventually_gt_atTop (max (d+η) 0)] with n hl hu hbound hall hlarge
  have hq : 0 < quota n := (le_max_right _ _).trans_lt hlarge
  have hp : 0 ≤ 1-(d+η)/quota n := by linarith [(div_lt_one hq).mpr ((le_max_left _ _).trans_lt hlarge)]
  have hp' : 0 ≤ 1-(d-η)/quota n := by linarith [(div_lt_one hq).mpr (show d-η < quota n by
    linarith [(le_max_left _ _).trans_lt hlarge])]
  have bounds := hbound _ _ hp hp' (by
      intro v hv
      have hh := hall ((v.1:ℝ),(v.2:ℝ)) hv
      change |quota n * LatticeAnnulus.outerFirst (2*n) (radius a n) v.1 v.2 - d| < η at hh
      rw [abs_lt] at hh
      constructor
      · have h := (le_div_iff₀ hq).mpr (show LatticeAnnulus.outerFirst (2*n) (radius a n) v.1 v.2 * quota n ≤ d+η by linarith [mul_comm (quota n) (LatticeAnnulus.outerFirst (2*n) (radius a n) v.1 v.2)])
        linarith
      · have h := (div_le_iff₀ hq).mpr (show d-η ≤ LatticeAnnulus.outerFirst (2*n) (radius a n) v.1 v.2 * quota n by linarith [mul_comm (quota n) (LatticeAnnulus.outerFirst (2*n) (radius a n) v.1 v.2)])
        linarith)
  change (1-(d+η)/quota n)^⌊c*quota n⌋₊ ≤ P n ∧ P n ≤ (1-(d-η)/quota n)^⌊c*quota n⌋₊ at bounds
  change dist _ (F (d+η)) < _ at hl
  change dist _ (F (d-η)) < _ at hu
  rw [Real.dist_eq, abs_lt] at hl hu ⊢
  rw [abs_lt] at hlow hhigh
  constructor <;> linarith

/-- From the origin, after the initial outward passage, completing the rounded
number of return excursions before escape has the same exponential limit. -/
theorem origin_excursion_limit {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun n : ℕ => μ.real (rounds (2*n) (launch n) (radius a n) (⌊c*quota n⌋₊+1) 0))
      atTop (𝓝 (Real.exp (-(6/a)*c))) := by
  apply limit_of_round_bounds ha hc
  filter_upwards [nested_radii ha] with n hn
  intro p q hp hq hh
  exact rounds_origin_bounds (by positivity) hn.2.1 (by linarith [hn.2.2.1]) hp hq hh _

end
end PlanarExcursion

namespace DiscReturn
open MeasureTheory Set Filter PlanarExcursion
open scoped Topology
noncomputable section

theorem ae_returns {r : ℝ} (hr : 2 < r) (z : Site) :
    ∀ᵐ w ∂μ, ∃ k, E (S z k w) ≤ r^2 := by
  let B : Set Path := {w | ¬ ∃ k, E (S z k w) ≤ r^2}
  have to_ae (h : μ.real B = 0) : ∀ᵐ w ∂μ, ∃ k, E (S z k w) ≤ r^2 := by
    rw [ae_iff]
    exact (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (measure_ne_top μ _)
  apply to_ae
  by_cases hz : E z ≤ r^2
  · have empty : B = ∅ := eq_empty_iff_forall_notMem.mpr (fun w hw =>
      hw ⟨0,by simpa [S,Erdos1165.position_zero] using hz⟩)
    simp [empty]
  have low : (r-1)^2 ≤ E z := (pow_le_pow_left₀ (by linarith) (by linarith : r-1 ≤ r) 2).trans (le_of_not_ge hz)
  let base := Real.log ((r-1)^2-1)
  let a := LatticeAnnulus.upper z.1 z.2 - base
  by_contra! bad
  have p : 0 < μ.real B := lt_of_le_of_ne measureReal_nonneg (Ne.symm bad)
  let T := max (r+2) (max (E z + 2) (Real.exp (a / μ.real B + base)+2))
  have tr : r+2 ≤ T := le_max_left _ _
  have tz : E z + 2 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have te : Real.exp (a/μ.real B + base)+2 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have high : E z ≤ (T+1)^2 := by nlinarith [sq_nonneg T]
  have hlog : a / μ.real B + base < Real.log (T^2-1) := by
    apply (Real.lt_log_iff_exp_lt (by nlinarith [sq_nonneg (T-2)])).mpr
    nlinarith [sq_nonneg (T-1)]
  have dpos : 0 < Real.log (T^2-1)-base := by
    unfold base
    apply sub_pos.mpr
    apply Real.log_lt_log (by nlinarith [sq_nonneg (r-2)])
    nlinarith [sq_lt_sq₀ (show 0 ≤ r-1 by linarith) (show 0 ≤ T by linarith) |>.mpr (show r-1<T by linarith)]
  have hinc : B ≤ᵐ[μ] escaped r T z := by
    filter_upwards [ae_reaches z T (by linarith)] with w ⟨k,hk⟩ hw
    exact ⟨k,hk,fun j _ => lt_of_not_ge (fun hj => hw ⟨j,hj⟩)⟩
  have ub := (LatticeAnnulus.annulus_hitting_bounds hr (show r<T by linarith) low high).2
  have law : μ.real (escaped r T z) = LatticeAnnulus.outerFirst r T z.1 z.2 :=
    LatticeAnnulus.canonical_outer_law _ _ _
  have bnd := (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hinc)).trans (law.le.trans ub)
  change μ.real B ≤ a / (Real.log (T^2-1)-base) at bnd
  have h1 := (le_div_iff₀ dpos).mp bnd
  have h2 := (div_lt_iff₀ p).mp (show a/μ.real B < Real.log (T^2-1)-base by linarith)
  linarith

end
end DiscReturn

namespace PointHitting
open MeasureTheory
noncomputable section
abbrev Site := ℤ × ℤ

def normSq (z : Site) : ℤ := z.1^2 + z.2^2
def potential (z : Site) : ℝ :=
  if normSq z = 0 then 0 else if normSq z = 1 then 64 else 80 + Real.log ((normSq z : ℝ) - 1)

def average (f : Site → ℝ) (z : Site) : ℝ :=
  (f (z + (1,0)) + f (z + (-1,0)) + f (z + (0,1)) + f (z + (0,-1))) / 4

private lemma cast_norm (z : Site) : (normSq z : ℝ) = LatticeAnnulus.energy z.1 z.2 := by
  simp [normSq, LatticeAnnulus.energy]

theorem potential_nonneg (z : Site) : 0 ≤ potential z := by
  have h0 : 0 ≤ normSq z := by unfold normSq; positivity
  unfold potential
  split
  · norm_num
  split
  · norm_num
  next h1 =>
    have h2 : 2 ≤ normSq z := by omega
    have h' : (2:ℝ) ≤ normSq z := by exact_mod_cast h2
    linarith [Real.log_nonneg (show (1:ℝ) ≤ normSq z - (1:ℝ) by linarith)]

/-- A fixed correction at the origin and its nearest neighbors makes the
logarithm a superharmonic barrier at every nonzero lattice site. -/
theorem superharmonic (z : Site) (hz : z ≠ 0) : average potential z ≤ potential z := by
  by_cases h : 4 < normSq z
  · have he : 4 < LatticeAnnulus.energy z.1 z.2 := by rw [← cast_norm]; exact_mod_cast h
    have hb := LatticeAnnulus.upper_superharmonic he
    have near (d : Site) (hd : d ∈ Erdos1165.steps) : 1 < normSq (z+d) := by
      have hgeneral (x y : ℤ) (h : 4 < x^2+y^2) : 1 < (x+1)^2+y^2 := by
        by_cases hx : -2 ≤ x
        · nlinarith
        · nlinarith [sq_nonneg (x+2), sq_nonneg y]
      rcases z with ⟨x,y⟩
      simp only [Erdos1165.steps, Set.mem_insert_iff, Set.mem_singleton_iff] at hd
      change 4 < x^2+y^2 at h
      rcases hd with rfl | rfl | rfl | rfl <;> simp [normSq] <;>
        nlinarith [hgeneral x y h, hgeneral (-x) y (by nlinarith), hgeneral y x (by nlinarith), hgeneral (-y) x (by nlinarith)]
    have form (p : Site) (h : 1 < normSq p) : potential p = 80 + LatticeAnnulus.upper p.1 p.2 := by
      simp [potential, show normSq p ≠ 0 by omega, show normSq p ≠ 1 by omega, cast_norm, LatticeAnnulus.upper]
    unfold average
    rw [form z (by omega), form _ (near (1,0) (by simp [Erdos1165.steps])),
      form _ (near (-1,0) (by simp [Erdos1165.steps])), form _ (near (0,1) (by simp [Erdos1165.steps])),
      form _ (near (0,-1) (by simp [Erdos1165.steps]))]
    simp [LatticeAnnulus.avg, sub_eq_add_neg] at hb ⊢
    linarith
  · rcases z with ⟨x,y⟩
    change ¬ 4 < x^2+y^2 at h
    have xb : -2 ≤ x ∧ x ≤ 2 := by
      constructor <;> by_contra! hh <;> nlinarith [sq_nonneg y, sq_nonneg (x+3), sq_nonneg (x-3)]
    have yb : -2 ≤ y ∧ y ≤ 2 := by
      constructor <;> by_contra! hh <;> nlinarith [sq_nonneg x, sq_nonneg (y+3), sq_nonneg (y-3)]
    have log3b := Real.log_le_sub_one_of_pos (by norm_num : 0 < (3:ℝ))
    have log4b := Real.log_le_sub_one_of_pos (by norm_num : 0 < (4:ℝ))
    have log8b := Real.log_le_sub_one_of_pos (by norm_num : 0 < (8:ℝ))
    have log3a := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)
    obtain ⟨_,_⟩ := xb
    obtain ⟨_,_⟩ := yb
    interval_cases x <;> interval_cases y
    all_goals try norm_num at h
    all_goals try norm_num at hz
    all_goals (norm_num [average, potential, normSq]; linarith)

/-- The escape probability from a ball before hitting its central lattice
point is bounded by the ratio of the starting and boundary potentials. -/
theorem point_escape {R : ℝ} (hR : 2 < R) (z : Site) :
    LatticeAnnulus.outerFirst 0 R z.1 z.2 ≤ potential z / (80 + Real.log (R^2-1)) := by
  let D := 80 + Real.log (R^2-1)
  have logpos := Real.log_nonneg (show 1 ≤ R^2-1 by nlinarith [sq_nonneg (R-2)])
  have hd : 0 < D := by unfold D; linarith
  have high (z : Site) (h : R^2 ≤ LatticeAnnulus.energy z.1 z.2) : D ≤ potential z := by
    rw [← cast_norm] at h
    have he : 1 < normSq z := by
      have h' : (1:ℝ) < (normSq z : ℝ) := by nlinarith [sq_nonneg (R-2)]
      exact_mod_cast h'
    unfold D potential
    simp only [if_neg (by omega : normSq z ≠ 0), if_neg (by omega : normSq z ≠ 1), add_le_add_iff_left]
    exact Real.log_le_log (by nlinarith [sq_nonneg (R-2)]) (by linarith)
  have bound (m : ℕ) (p : Site) :
      D * LatticeAnnulus.cross 0 R 0 m p.1 p.2 ≤ potential p := by
    induction m generalizing p with
    | zero =>
      by_cases ho : R^2 ≤ LatticeAnnulus.energy p.1 p.2
      · simpa [LatticeAnnulus.cross,ho] using high p ho
      · by_cases hi : LatticeAnnulus.energy p.1 p.2 ≤ 0 <;> simpa [LatticeAnnulus.cross,ho,hi] using potential_nonneg p
    | succ m ih =>
      by_cases ho : R^2 ≤ LatticeAnnulus.energy p.1 p.2
      · simpa [LatticeAnnulus.cross,ho] using high p ho
      by_cases hi : LatticeAnnulus.energy p.1 p.2 ≤ 0
      · simpa [LatticeAnnulus.cross,ho,hi] using potential_nonneg p
      have hp : p ≠ 0 := by rintro rfl; simp [LatticeAnnulus.energy] at hi
      have h₁ := ih (p+(1,0))
      have h₂ := ih (p+(-1,0))
      have h₃ := ih (p+(0,1))
      have h₄ := ih (p+(0,-1))
      have hs := superharmonic p hp
      simp only [LatticeAnnulus.cross, ho, if_false, zero_pow (by decide : 2≠0), hi, LatticeAnnulus.avg]
      unfold average at hs
      simp [sub_eq_add_neg] at h₁ h₂ h₃ h₄ ⊢
      linarith
  apply ciSup_le
  intro m
  exact (le_div_iff₀ hd).mpr (by simpa [mul_comm] using bound m z)

open PlanarExcursion MeasureTheory Filter Set
open scoped Topology

def asComplex (z : Site) : ℂ := ⟨z.1,z.2⟩
def length (z : Site) := ‖asComplex z‖

lemma length_nonneg (z : Site) : 0 ≤ length z := norm_nonneg _
lemma length_sq (z : Site) : length z^2 = E z := by
  rw [length, Complex.sq_norm, Complex.normSq_apply]
  dsimp [asComplex,E,LatticeAnnulus.energy]
  ring

private lemma complex_sub (z x : Site) : asComplex (z-x) = asComplex z - asComplex x := by
  apply Complex.ext <;> simp [asComplex]

lemma length_sub_le (z x : Site) : length (z-x) ≤ length z + length x := by
  unfold length
  rw [complex_sub]
  exact norm_sub_le _ _

lemma reverse_triangle (z x : Site) : length z - length x ≤ length (z-x) := by
  unfold length
  rw [complex_sub]
  exact norm_sub_norm_le _ _

def missed (s : ℝ) (z x : Site) : Set Path :=
  {w | ∃ k, s^2 ≤ E (S z k w) ∧ ∀ j ≤ k, S z j w ≠ x}

private lemma pos_sq_nonzero {y : Site} (hy : y ≠ 0) : 0 < E y := by
  rcases y with ⟨u,v⟩
  by_cases hu : u=0
  · subst u
    have hv : v ≠ 0 := by rintro rfl; exact hy rfl
    simpa [E,LatticeAnnulus.energy] using (sq_pos_of_ne_zero (by exact_mod_cast hv : (v:ℝ) ≠ 0))
  · unfold E LatticeAnnulus.energy
    have h := sq_pos_of_ne_zero (by exact_mod_cast hu : (u:ℝ) ≠ 0)
    dsimp
    linarith [sq_nonneg (v:ℝ)]

lemma measurable_missed (s : ℝ) (z x : Site) : MeasurableSet (missed s z x) := by
  have hm (k : ℕ) : Measurable (fun w => S z k w) := by unfold S Erdos1165.position; fun_prop
  have he (k : ℕ) : Measurable (fun w => E (S z k w)) := (measurable_of_countable (f := E)).comp (hm k)
  unfold missed
  simp only [Set.ofPred_exists, Set.ofPred_forall, Set.ofPred_and]
  measurability

def missBound (n s : ℝ) := (80 + Real.log ((3*n)^2)) / (80 + Real.log ((s-n)^2-1))

/-- On an outward excursion from the closed disc of radius 2n, the chance
of reaching radius s without visiting a given site of radius at most n. -/
theorem miss_bound {n s : ℝ} (hn : 1 ≤ n) (hs : 2 < s-n) (z x : Site)
    (hz : length z ≤ 2*n) (hx : length x ≤ n) :
    μ.real (missed s z x) ≤ missBound n s := by
  let R := s-n
  have hR : 0 ≤ R := by dsimp [R]; linarith
  have move (j : ℕ) (w : Path) : S (z-x) j w = S z j w - x := by unfold S; abel
  have inc : missed s z x ⊆ escaped 0 R (z-x) := by
    rintro w ⟨k,hk,hprior⟩
    refine ⟨k,?_,?_⟩
    · rw [move, ← length_sq] at ⊢
      rw [← length_sq] at hk
      have hsk := (sq_le_sq₀ (show 0 ≤ s by linarith) (length_nonneg _)).mp hk
      apply (sq_le_sq₀ hR (length_nonneg _)).mpr
      dsimp [R]; linarith [reverse_triangle (S z k w) x]
    · intro j hj
      rw [move]
      simpa using pos_sq_nonzero (sub_ne_zero.mpr (hprior j hj.le))
  have he : μ.real (escaped 0 R (z-x)) = LatticeAnnulus.outerFirst 0 R (z-x).1 (z-x).2 :=
    LatticeAnnulus.canonical_outer_law 0 R (z-x)
  have hpot : potential (z-x) ≤ 80 + Real.log ((3*n)^2) := by
    have bound := (length_sub_le z x).trans (show length z + length x ≤ 3*n by linarith)
    have sqb : (normSq (z-x) : ℝ) ≤ (3*n)^2 := by
      rw [cast_norm, show LatticeAnnulus.energy (z-x).1 (z-x).2 = E (z-x) from rfl, ← length_sq]
      exact pow_le_pow_left₀ (length_nonneg _) bound 2
    have hlog := Real.log_nonneg (show 1 ≤ (3*n)^2 by nlinarith [sq_nonneg (3*n-3)])
    unfold potential
    split
    · linarith
    split
    · linarith
    next h =>
      have hnn : 0 ≤ normSq (z-x) := by unfold normSq; positivity
      have h2 : 2 ≤ normSq (z-x) := by omega
      have h2' : (2:ℝ) ≤ normSq (z-x) := by exact_mod_cast h2
      linarith [Real.log_le_log (show (0:ℝ) < normSq (z-x)-(1:ℝ) by linarith) (show (normSq (z-x):ℝ)-1 ≤ (3*n)^2 by linarith)]
  apply (measureReal_mono (μ := μ) inc).trans
  rw [he]
  apply (point_escape hs _).trans
  apply div_le_div_of_nonneg_right hpot
  have hl := Real.log_nonneg (show 1 ≤ R^2-1 by dsimp [R]; nlinarith [sq_nonneg (s-n-2)])
  linarith
end
end PointHitting

namespace RadialMarks
open MeasureTheory Set Filter PlanarExcursion
open PointHitting (length length_sq length_nonneg)
open scoped ENNReal Topology
noncomputable section

def shell (s : ℝ) (z : Site) := s-1 ≤ length z ∧ length z ≤ s+1
def hit (r R : ℝ) (b : Bool) (z : Site) := if b then length z ≤ r else R ≤ length z
def back (s : ℝ) (b : Bool) (z : Site) := if b then s ≤ length z else length z ≤ s
def between (r R : ℝ) (z : Site) := r < length z ∧ length z < R

def cycle (r s R : ℝ) (b : Bool) (z : Site) (w : Path) (k : ℕ) :=
  ∃ j ≤ k, hit r R b (S z j w) ∧ (∀ i < j, between r R (S z i w)) ∧
    back s b (S z k w) ∧ ∀ i, j ≤ i → i < k → ¬back s b (S z i w)

private lemma incompatible {r R : ℝ} {b : Bool} {z : Site} (h : hit r R b z) : ¬between r R z := by
  intro ⟨lo,hi⟩
  cases b <;> simp [hit] at h <;> linarith

private lemma unique {r s R : ℝ} (hr : r<R) {b b' : Bool} {z : Site} {w : Path} {k k' : ℕ}
    (h : cycle r s R b z w k) (h' : cycle r s R b' z w k') : b = b' ∧ k=k' := by
  obtain ⟨j,hj,hh,hbefore,hback,hfirst⟩ := h
  obtain ⟨j',hj',hh',hbefore',hback',hfirst'⟩ := h'
  have je : j=j' := by
    rcases lt_trichotomy j j' with ht | ht | ht
    · exact False.elim (incompatible hh (hbefore' _ ht))
    · exact ht
    · exact False.elim (incompatible hh' (hbefore _ ht))
  subst j'
  have be : b=b' := by
    cases b <;> cases b' <;> simp_all [hit] <;> linarith
  subst b'
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy k k' with ht | ht | ht
  · exact False.elim (hfirst' _ hj ht hback)
  · exact ht
  · exact False.elim (hfirst _ hj' ht hback')

private lemma cycle_congr {r s R : ℝ} {b : Bool} {z : Site} {w v : Path} {k : ℕ}
    (h : ∀ j ≤ k, S z j w = S z j v) (c : cycle r s R b z w k) : cycle r s R b z v k := by
  obtain ⟨j,hj,hh,pre,hb,first⟩ := c
  exact ⟨j,hj,h j hj ▸ hh,fun i hi => h i (by omega) ▸ pre i hi,h k le_rfl ▸ hb,
    fun i hi hik => h i hik.le ▸ first i hi hik⟩

lemma jump (z : Site) (i : ℕ) (w : Path) (h : w i ∈ Erdos1165.steps) :
    |length (S z (i+1) w)-length (S z i w)| ≤ 1 := by
  have en : E (w i) = 1 := by
    simp only [Erdos1165.steps,Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with h | h | h | h <;> rw [h] <;> norm_num [E,LatticeAnnulus.energy]
  have unit : length (w i)=1 := by rw [← length_sq] at en; nlinarith [length_nonneg (w i)]
  have step : PointHitting.asComplex (S z (i+1) w) - PointHitting.asComplex (S z i w) = PointHitting.asComplex (w i) := by
    apply Complex.ext <;> simp [PointHitting.asComplex,S,Erdos1165.position_succ]
  have bound := abs_norm_sub_norm_le (PointHitting.asComplex (S z (i+1) w)) (PointHitting.asComplex (S z i w))
  rw [step] at bound
  exact bound.trans_eq unit

private lemma ends_shell {r s R : ℝ} (hrs : r<s) (hsR : s<R) {b : Bool} {z : Site} {w : Path} {k : ℕ}
    (steps : ∀ i, w i ∈ Erdos1165.steps) (h : cycle r s R b z w k) : shell s (S z k w) := by
  obtain ⟨j,hj,hh,_,hb,hfirst⟩ := h
  have lt : j<k := by
    rcases hj.lt_or_eq with q | rfl
    · exact q
    · cases b <;> simp [hit,back] at hh hb <;> linarith
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have prior := hfirst i (by omega) (by omega)
  have step := abs_le.mp (jump z i w (steps i))
  cases b <;> simp [back] at prior hb <;> constructor <;> linarith

def label (r s R : ℝ) (b : Bool) (z : Site) (i : ℕ × Site) : Set (Fin i.1 → Site) :=
  {v | cycle r s R b z (PlanarExcursion.extend v) i.1 ∧ S z i.1 (PlanarExcursion.extend v) = i.2 ∧ shell s i.2}

lemma label_iff {r s R : ℝ} {b : Bool} {z : Site} {i : ℕ × Site} {w : Path} :
    w ∈ WalkRestart.past i.1 ⁻¹' label r s R b z i ↔
      cycle r s R b z w i.1 ∧ S z i.1 w = i.2 ∧ shell s i.2 := by
  change (_ ∧ _ ∧ _) ↔ _
  rw [prefix_position z w le_rfl]
  exact ⟨fun ⟨h,he,hs⟩ => ⟨cycle_congr (fun _ => prefix_position z w) h,he,hs⟩,
    fun ⟨h,he,hs⟩ => ⟨cycle_congr (fun _ hj => (prefix_position z w hj).symm) h,he,hs⟩⟩

def kernel (r s R : ℝ) (hr : r<R) : MarkedRestart.Kernel Site Site (ℕ × Site) where
  time := fun _ _ i => i.1
  next := fun _ _ i => i.2
  label := label r s R
  meas := fun _ _ _ => (Set.to_countable _).measurableSet
  disj := by
    intro z h j hj
    apply Set.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨hc,he,_⟩ := label_iff.mp hw
    obtain ⟨hc',he',_⟩ := label_iff.mp hw'
    obtain ⟨be,te⟩ := unique hr hc hc'
    exact hj (Prod.ext be (Prod.ext te (he.symm.trans ((congrArg (fun t => S z t w) te).trans he'))))

private lemma futures {s : ℝ} (hs : 2<s) :
    ∀ᵐ w ∂μ, ∀ (m : ℕ) (p : Site) (b : Bool), ∃ t, back s b (S p t (WalkRestart.future m w)) := by
  rw [ae_all_iff]; intro m; rw [ae_all_iff]; intro p; rw [ae_all_iff]; intro b
  have hm : MeasurePreserving (WalkRestart.future (α := Site) m) μ μ :=
    ⟨by unfold WalkRestart.future; fun_prop,Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => stepLaw)
      (f := fun i => m+i) (fun _ _ h => Nat.add_left_cancel h)⟩
  have bare : ∀ᵐ w ∂μ, ∃ t, back s b (S p t w) := by
    cases b with
    | false =>
      filter_upwards [DiscReturn.ae_returns hs p] with w ⟨t,ht⟩
      exact ⟨t,(sq_le_sq₀ (length_nonneg _) (by linarith)).mp (by rwa [length_sq])⟩
    | true =>
      filter_upwards [ae_reaches p s (by linarith)] with w ⟨t,ht⟩
      exact ⟨t,(sq_le_sq₀ (by linarith) (length_nonneg _)).mp (by rwa [length_sq])⟩
  exact hm.quasiMeasurePreserving.ae bare

private lemma true_no_escape {r s R : ℝ} (hr : 0≤r) (hR : r<R) {z : Site} {w : Path} {k : ℕ}
    (h : cycle r s R true z w k) : w ∉ escaped r R z := by
  obtain ⟨j,_,hj,hpre,_,_⟩ := h
  change length (S z j w) ≤ r at hj
  rintro ⟨i,hi,hbefore⟩
  rw [← length_sq] at hi
  have hlen := (sq_le_sq₀ (show 0 ≤ R by linarith) (length_nonneg _)).mp hi
  rcases lt_trichotomy i j with ht | rfl | ht
  · exact (not_lt_of_ge hlen) (hpre _ ht).2
  · linarith
  · have bad := hbefore j ht
    rw [← length_sq] at bad
    exact (not_lt_of_ge (pow_le_pow_left₀ (length_nonneg _) hj 2)) bad

private lemma false_escapes {r s R : ℝ} (hr : 0≤r) (hR : r<R) {z : Site} {w : Path} {k : ℕ}
    (h : cycle r s R false z w k) : w ∈ escaped r R z := by
  obtain ⟨j,_,hj,hpre,_,_⟩ := h
  change R ≤ length (S z j w) at hj
  refine ⟨j,?_,?_⟩
  · rw [← length_sq]; exact pow_le_pow_left₀ (by linarith) hj 2
  · intro i hi
    rw [← length_sq]
    exact (sq_lt_sq₀ hr (length_nonneg _)).mpr (hpre i hi).1

lemma some_cycle {r s R : ℝ} (_hr : 0≤r) (hs : 2<s) (hrs : r<s) (hsR : s<R) (z : Site) :
    ∀ᵐ w ∂μ, ∃ (b : Bool) (i : ℕ × Site), w ∈ WalkRestart.past i.1 ⁻¹' label r s R b z i := by
  classical
  filter_upwards [ae_steps,ae_reaches z R (by linarith),futures hs] with w steps ⟨u,hu⟩ hf
  have ex : ∃ j, length (S z j w) ≤ r ∨ R ≤ length (S z j w) :=
    ⟨u,Or.inr ((sq_le_sq₀ (by linarith) (length_nonneg _)).mp (by rwa [length_sq]))⟩
  let j := Nat.find ex
  have pre (i : ℕ) (hi : i < j) : between r R (S z i w) := by
    have bad := Nat.find_min ex hi
    push Not at bad
    exact bad
  have assemble (b : Bool) (hb : hit r R b (S z j w)) :
      ∃ i : ℕ × Site, w ∈ WalkRestart.past i.1 ⁻¹' label r s R b z i := by
    obtain ⟨t,ht⟩ := hf j (S z j w) b
    have ex2 : ∃ k, j≤k ∧ back s b (S z k w) := ⟨j+t,by omega,by rwa [restart]⟩
    let k := Nat.find ex2
    obtain ⟨hj,hk⟩ := Nat.find_spec ex2
    have cyc : cycle r s R b z w k :=
      ⟨j,hj,hb,pre,hk,fun i hi hik h => Nat.find_min ex2 hik ⟨hi,h⟩⟩
    exact ⟨(k,S z k w),label_iff.mpr ⟨cyc,rfl,ends_shell hrs hsR steps cyc⟩⟩
  rcases Nat.find_spec ex with h | h
  · exact ⟨true,assemble true h⟩
  · exact ⟨false,assemble false h⟩

private lemma measurable_escape (r R : ℝ) (z : Site) : MeasurableSet (escaped r R z) := by
  have he (k : ℕ) : Measurable (fun w => E (S z k w)) := by
    apply (measurable_of_countable (f := E)).comp
    unfold S Erdos1165.position
    fun_prop
  unfold escaped
  simp only [Set.ofPred_exists,Set.ofPred_forall,Set.ofPred_and]
  measurability

/-- The next mark has exactly the usual annulus crossing probability and its
complement, even though recording the mark includes the return to the middle shell. -/
theorem mass_marks {r s R : ℝ} (hr : 0≤r) (hs : 2<s) (hrs : r<s) (hsR : s<R) (b : Bool) (z : Site) :
    MarkedRestart.mass (kernel r s R (hrs.trans hsR)) stepLaw b z =
      ENNReal.ofReal (if b then 1-LatticeAnnulus.outerFirst r R z.1 z.2 else LatticeAnnulus.outerFirst r R z.1 z.2) := by
  let K := kernel r s R (hrs.trans hsR)
  let H := fun b => ⋃ i : ℕ × Site, WalkRestart.past i.1 ⁻¹' label r s R b z i
  have mass : MarkedRestart.mass K stepLaw b z = μ (H b) := by
    unfold MarkedRestart.mass
    symm
    apply measure_iUnion
    · intro i j hij; exact K.disj z (show (b,i) ≠ (b,j) from fun e => hij (Prod.mk.inj e).2)
    · intro i; exact (Set.to_countable _).measurableSet.preimage (by unfold WalkRestart.past; fun_prop)
  have yes {w : Path} (h : w ∈ H true) : w ∉ escaped r R z := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact true_no_escape hr (hrs.trans hsR) (label_iff.mp hi).1
  have no {w : Path} (h : w ∈ H false) : w ∈ escaped r R z := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact false_escapes hr (hrs.trans hsR) (label_iff.mp hi).1
  have total : ∀ᵐ w ∂μ, w ∈ H true ∨ w ∈ H false := by
    filter_upwards [some_cycle hr hs hrs hsR z] with w ⟨mark,i,hi⟩
    cases mark
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i,hi⟩)
    · exact Or.inl (Set.mem_iUnion.mpr ⟨i,hi⟩)
  have law : μ.real (escaped r R z) = LatticeAnnulus.outerFirst r R z.1 z.2 := LatticeAnnulus.canonical_outer_law _ _ _
  rw [mass,← law]
  cases b with
  | false =>
    have eq : H false =ᵐ[μ] escaped r R z := eventuallyEq_set.mpr (total.mono (fun w hw =>
      ⟨no,fun h => hw.resolve_left (fun ht => yes ht h)⟩))
    rw [measure_congr eq]; simp [measureReal_def]
  | true =>
    have eq : H true =ᵐ[μ] (escaped r R z)ᶜ := eventuallyEq_set.mpr (total.mono (fun w hw =>
      ⟨yes,fun h => hw.resolve_right (fun ht => h (no ht))⟩))
    rw [measure_congr eq]; simp only [if_true]
    rw [← probReal_univ (μ:=μ),← measureReal_compl (measurable_escape r R z)]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

end
end RadialMarks

namespace AnnulusAccuracy
open MeasureTheory Set PlanarExcursion RadialMarks
open PointHitting (length length_sq length_nonneg)
noncomputable section

def ideal (r s R : ℝ) := (Real.log s-Real.log r)/(Real.log R-Real.log r)
def error (r R : ℝ) := 8/(r*(Real.log R-Real.log r))

private lemma log_window {r x v : ℝ} (hr : 4 ≤ r) (hx : r ≤ x)
    (lo : (x-2)^2 ≤ v) (hi : v ≤ (x+2)^2) :
    2*Real.log x-8/r ≤ Real.log v ∧ Real.log v ≤ 2*Real.log x+8/r := by
  have rp : 0<r := by linarith
  have xp : 0<x := by linarith
  have xm : 0<x-2 := by linarith
  have xp' : 0<x+2 := by linarith
  have vl := Real.log_le_log (sq_pos_of_pos xm) lo
  have vu := Real.log_le_log ((sq_pos_of_pos xm).trans_le lo) hi
  rw [Real.log_pow] at vl vu
  norm_num at vl vu
  have lower := Real.log_le_sub_one_of_pos (div_pos xp xm)
  have upper := Real.log_le_sub_one_of_pos (div_pos xp' xp)
  rw [Real.log_div xp.ne' xm.ne'] at lower
  rw [Real.log_div xp'.ne' xp.ne'] at upper
  have rd : x/(x-2)-1 = 2/(x-2) := by field_simp; ring
  have ru : (x+2)/x-1 = 2/x := by field_simp; ring
  rw [rd] at lower; rw [ru] at upper
  have cmp : 2/(x-2) ≤ 4/r := (div_le_div_iff₀ xm rp).mpr (by linarith)
  have cmp' : 2/x ≤ 4/r := (div_le_div_iff₀ xp rp).mpr (by linarith)
  rw [show 8/r = 2*(4/r) by ring]
  constructor <;> linarith

/-- For every starting point within one unit of radius s, with r≥4 and
r<s<R, the error in the radial exit probability is at most 8/[r log(R/r)]. -/
theorem accuracy {r s R : ℝ} (hr : 4 ≤ r) (hrs : r<s) (hsR : s<R) {z : Site} (hz : shell s z) :
    |LatticeAnnulus.outerFirst r R z.1 z.2 - ideal r s R| ≤ error r R := by
  let p := LatticeAnnulus.outerFirst r R z.1 z.2
  let a := LatticeAnnulus.lower z.1 z.2
  let l := Real.log (r^2+1)
  let u := Real.log ((R+1)^2+1)
  let a' := LatticeAnnulus.upper z.1 z.2
  let l' := Real.log ((r-1)^2-1)
  let u' := Real.log (R^2-1)
  let e := 8/r
  have eq : E z = length z^2 := (length_sq _).symm
  have low : (s-1)^2 ≤ E z := by rw [eq]; exact pow_le_pow_left₀ (by linarith) hz.1 2
  have high : E z ≤ (s+1)^2 := by rw [eq]; exact pow_le_pow_left₀ (length_nonneg _) hz.2 2
  have bounds := LatticeAnnulus.annulus_hitting_bounds (show 2<r by linarith) (hrs.trans hsR)
    (show (r-1)^2 ≤ E z from (pow_le_pow_left₀ (by linarith) (by linarith : r-1 ≤ s-1) 2).trans low)
    (show E z ≤ (R+1)^2 from high.trans (pow_le_pow_left₀ (by linarith) (by linarith) 2))
  change (a-l)/(u-l) ≤ p ∧ p ≤ (a'-l')/(u'-l') at bounds
  have ul : 0<u-l := by
    apply sub_pos.mpr; apply Real.log_lt_log (by positivity)
    nlinarith [mul_pos (show 0<R+1-r by linarith) (show 0<R+1+r by linarith)]
  have ul' : 0<u'-l' := by
    apply sub_pos.mpr; apply Real.log_lt_log (by nlinarith [sq_nonneg (r-2)])
    nlinarith [mul_pos (show 0<R-(r-1) by linarith) (show 0<R+(r-1) by linarith)]
  have plaw : μ.real (escaped r R z) = p := LatticeAnnulus.canonical_outer_law _ _ _
  have pp : 0≤p := plaw ▸ measureReal_nonneg
  have pu : p≤1 := plaw ▸ measureReal_le_one
  have ac : 2*Real.log s-e ≤ a := (log_window hr hrs.le
    (show (s-2)^2 ≤ E z+1 by nlinarith) (show E z+1 ≤ (s+2)^2 by nlinarith)).1
  have ac' : a' ≤ 2*Real.log s+e := (log_window hr hrs.le
    (show (s-2)^2 ≤ E z-1 by nlinarith) (show E z-1 ≤ (s+2)^2 by nlinarith)).2
  have lc : l ≤ 2*Real.log r+e := (log_window hr le_rfl
    (show (r-2)^2 ≤ r^2+1 by nlinarith) (show r^2+1 ≤ (r+2)^2 by nlinarith)).2
  have lc' : 2*Real.log r-e ≤ l' := (log_window hr le_rfl
    (show (r-2)^2 ≤ (r-1)^2-1 by nlinarith) (show (r-1)^2-1 ≤ (r+2)^2 by nlinarith)).1
  have uc : u ≤ 2*Real.log R+e := (log_window hr (hrs.trans hsR).le
    (show (R-2)^2 ≤ (R+1)^2+1 by nlinarith) (show (R+1)^2+1 ≤ (R+2)^2 by nlinarith)).2
  have uc' : 2*Real.log R-e ≤ u' := (log_window hr (hrs.trans hsR).le
    (show (R-2)^2 ≤ R^2-1 by nlinarith) (show R^2-1 ≤ (R+2)^2 by nlinarith)).1
  have one : 0≤1-p := by linarith
  have ll := mul_le_mul_of_nonneg_left lc one
  have uu := mul_le_mul_of_nonneg_left uc pp
  have ll' := mul_le_mul_of_nonneg_left lc' one
  have uu' := mul_le_mul_of_nonneg_left uc' pp
  let d := Real.log R-Real.log r
  have dp : 0<d := sub_pos.mpr (Real.log_lt_log (by linarith) (hrs.trans hsR))
  have down : Real.log s - Real.log r - e ≤ p*d := by
    dsimp [d]
    nlinarith [(div_le_iff₀ ul).mp bounds.1]
  have up : p*d ≤ Real.log s-Real.log r+e := by
    dsimp [d]
    nlinarith [(le_div_iff₀ ul').mp bounds.2]
  have eh : error r R = e/d := by unfold error e d; rw [div_div]
  rw [eh,abs_le]
  change -(e/d) ≤ p-(Real.log s-Real.log r)/d ∧ p-(Real.log s-Real.log r)/d ≤ e/d
  constructor
  · have bd := (div_le_iff₀ dp).mpr down
    rw [sub_div] at bd
    linarith
  · have bd := (le_div_iff₀ dp).mpr up
    rw [add_div] at bd
    linarith

end
end AnnulusAccuracy

namespace RadialCounts
open MeasureTheory Filter Set PlanarExcursion RadialMarks MarkedRestart AnnulusAccuracy
open scoped ENNReal Topology
noncomputable section

def outcome (r s R : ℝ) (b : Bool) := if b then 1-ideal r s R else ideal r s R

end
end RadialCounts

namespace LevelTrace
open MeasureTheory Set Filter PlanarExcursion RadialMarks AnnulusAccuracy RadialCounts
open PointHitting (length)
open scoped ENNReal Topology
noncomputable section

/-- A step of the radial level chain, stopped at its first neighboring level,
with the current and adjacent radii recorded explicitly. -/
structure Hop where
  inner : ℝ
  middle : ℝ
  outer : ℝ
  inward : Bool
  positive : 4 ≤ inner
  innerGap : inner+1 < middle
  outerGap : middle+1 < outer

def dest (h : Hop) := if h.inward then h.inner else h.outer

def first (h : Hop) (z : Site) (w : Path) (j : ℕ) :=
  hit h.inner h.outer h.inward (S z j w) ∧ ∀ i < j, between h.inner h.outer (S z i w)

def label (h : Hop) (z : Site) (i : ℕ × Site) : Set (Fin i.1 → Site) :=
  {v | first h z (PlanarExcursion.extend v) i.1 ∧ S z i.1 (PlanarExcursion.extend v) = i.2 ∧ shell (dest h) i.2}

private lemma first_congr {h : Hop} {z : Site} {w v : Path} {j : ℕ}
    (he : ∀ i ≤ j, S z i w = S z i v) (hfirst : first h z w j) : first h z v j := by
  exact ⟨he j le_rfl ▸ hfirst.1,fun i hi => he i hi.le ▸ hfirst.2 i hi⟩

lemma label_iff {h : Hop} {z : Site} {w : Path} {i : ℕ × Site} :
    w ∈ WalkRestart.past i.1 ⁻¹' label h z i ↔ first h z w i.1 ∧ S z i.1 w = i.2 ∧ shell (dest h) i.2 := by
  change (_ ∧ _ ∧ _) ↔ _
  rw [prefix_position z w le_rfl]
  refine ⟨fun ⟨q,e,s⟩ => ⟨first_congr (fun _ => prefix_position z w) q,e,s⟩,
    fun ⟨q,e,s⟩ => ⟨first_congr (fun _ hi => (prefix_position z w hi).symm) q,e,s⟩⟩

private lemma no_hit {r R : ℝ} {b : Bool} {z : Site} (h : hit r R b z) : ¬between r R z := by
  intro ⟨lo,hi⟩; cases b <;> simp [hit] at h <;> linarith

lemma contact_unique {r R : ℝ} (hr : r<R) {z : Site} {w : Path} {b b' : Bool} {j k : ℕ}
    (hb : hit r R b (S z j w)) (pr : ∀ i < j, between r R (S z i w))
    (hb' : hit r R b' (S z k w)) (pr' : ∀ i < k, between r R (S z i w)) : b=b' ∧ j=k := by
  rcases lt_trichotomy j k with h | rfl | h
  · exact False.elim (no_hit hb (pr' _ h))
  · refine ⟨?_,rfl⟩
    cases b <;> cases b' <;> simp_all [hit] <;> linarith
  · exact False.elim (no_hit hb' (pr _ h))

lemma disjoint_labels (h : Hop) (z : Site) : Pairwise (fun i j : ℕ × Site => Disjoint
    (WalkRestart.past i.1 ⁻¹' label h z i) (WalkRestart.past j.1 ⁻¹' label h z j)) := by
  rintro i j hij
  apply Set.disjoint_left.mpr
  intro w hw hw'
  obtain ⟨⟨u,p⟩,he,_⟩ := label_iff.mp hw
  obtain ⟨⟨u',p'⟩,he',_⟩ := label_iff.mp hw'
  have t := (contact_unique (by linarith [h.innerGap,h.outerGap]) u p u' p').2
  exact hij (Prod.ext t (he.symm.trans ((congrArg (fun i => S z i w) t).trans he')))

private lemma ends_near {h : Hop} {z : Site} {w : Path} {k : ℕ} (hz : shell h.middle z)
    (steps : ∀ i, w i ∈ Erdos1165.steps) (hf : first h z w k) : shell (dest h) (S z k w) := by
  obtain ⟨atK,before⟩ := hf
  have lo := h.innerGap
  have hi := h.outerGap
  obtain ⟨zl,zu⟩ := hz
  cases k with
  | zero =>
    simp only [S,Erdos1165.position_zero,add_zero] at atK
    cases hb : h.inward <;> simp [hit,hb] at atK <;> linarith
  | succ i =>
    have prior := before i (by omega)
    obtain ⟨pl,pu⟩ := prior
    obtain ⟨dl,du⟩ := abs_le.mp (RadialMarks.jump z i w (steps i))
    cases hb : h.inward <;> simp [hit,hb] at atK <;> simp [dest,hb,shell] <;> constructor <;> linarith

lemma mass_eq (h : Hop) (z : Site) (hz : shell h.middle z) :
    (∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' label h z i)) =
      ENNReal.ofReal (if h.inward then 1-LatticeAnnulus.outerFirst h.inner h.outer z.1 z.2
        else LatticeAnnulus.outerFirst h.inner h.outer z.1 z.2) := by
  have hr := h.positive
  have hrs : h.inner<h.middle := by linarith [h.innerGap]
  have hsR : h.middle<h.outer := by linarith [h.outerGap]
  let K := RadialMarks.kernel h.inner h.middle h.outer (hrs.trans hsR)
  have hd : Pairwise (fun i j : ℕ × Site => Disjoint
      (WalkRestart.past i.1 ⁻¹' RadialMarks.label h.inner h.middle h.outer h.inward z i)
      (WalkRestart.past j.1 ⁻¹' RadialMarks.label h.inner h.middle h.outer h.inward z j)) :=
    fun i j ne => K.disj z (show (h.inward,i) ≠ (h.inward,j) from fun e => ne (Prod.mk.inj e).2)
  rw [← RadialMarks.mass_marks (by linarith) (by linarith) hrs hsR]
  unfold MarkedRestart.mass
  change _ = ∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' RadialMarks.label h.inner h.middle h.outer h.inward z i)
  rw [← measure_iUnion (disjoint_labels h z) (fun i => (Set.to_countable _).measurableSet.preimage (by unfold WalkRestart.past; fun_prop)),
    ← measure_iUnion hd (fun i => (Set.to_countable _).measurableSet.preimage (by unfold WalkRestart.past; fun_prop))]
  apply measure_congr
  apply eventuallyEq_set.mpr
  filter_upwards [ae_steps,RadialMarks.some_cycle (by linarith : 0≤h.inner) (by linarith : 2<h.middle) hrs hsR z]
    with w steps ⟨b,i,rec⟩
  constructor
  · intro hw
    obtain ⟨j,hw⟩ := Set.mem_iUnion.mp hw
    obtain ⟨⟨hh,hp⟩,_,_⟩ := label_iff.mp hw
    obtain ⟨⟨k,_,hh',hp',_⟩,_,_⟩ := RadialMarks.label_iff.mp rec
    have eb := (contact_unique (hrs.trans hsR) hh hp hh' hp').1
    subst b; exact Set.mem_iUnion.mpr ⟨i,rec⟩
  · intro hw
    obtain ⟨j,hw⟩ := Set.mem_iUnion.mp hw
    obtain ⟨⟨k,_,hh,hp,_⟩,_,_⟩ := RadialMarks.label_iff.mp hw
    have hf : first h z w k := ⟨hh,hp⟩
    exact Set.mem_iUnion.mpr ⟨(k,S z k w),label_iff.mpr ⟨hf,rfl,ends_near hz steps hf⟩⟩

end
end LevelTrace

namespace InwardReturn
open MeasureTheory Set Filter PlanarExcursion RadialMarks
open PointHitting (length length_nonneg length_sq)
open scoped ENNReal Topology
noncomputable section

def contact (s : ℝ) (z : Site) (w : Path) (k : ℕ) :=
  length (S z k w) ≤ s ∧ ∀ i < k, s < length (S z i w)

def label (s : ℝ) (z : Site) (i : ℕ × Site) : Set (Fin i.1 → Site) :=
  {v | contact s z (PlanarExcursion.extend v) i.1 ∧ S z i.1 (PlanarExcursion.extend v)=i.2 ∧ shell s i.2}

lemma label_iff {s : ℝ} {z : Site} {i : ℕ × Site} {w : Path} :
    w ∈ WalkRestart.past i.1 ⁻¹' label s z i ↔ contact s z w i.1 ∧ S z i.1 w=i.2 ∧ shell s i.2 := by
  change (_ ∧ _ ∧ _) ↔ _
  rw [prefix_position z w le_rfl]
  unfold contact
  simp only [prefix_position z w le_rfl]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩; exact ⟨⟨a,fun j hj => prefix_position z w hj.le ▸ b j hj⟩,c,d⟩
  · rintro ⟨⟨a,b⟩,c,d⟩; exact ⟨⟨a,fun j hj => (prefix_position z w hj.le).symm ▸ b j hj⟩,c,d⟩

lemma disjoint (s : ℝ) (z : Site) : Pairwise (fun i j : ℕ × Site =>
    Disjoint (WalkRestart.past i.1 ⁻¹' label s z i) (WalkRestart.past j.1 ⁻¹' label s z j)) := by
  intro i j ne
  apply Set.disjoint_left.mpr; intro w hw hw'
  obtain ⟨⟨a,b⟩,c,_⟩ := label_iff.mp hw
  obtain ⟨⟨a',b'⟩,c',_⟩ := label_iff.mp hw'
  have eq : i.1=j.1 := by rcases lt_trichotomy i.1 j.1 with h | h | h; exact False.elim ((b' _ h).not_ge a); exact h; exact False.elim ((b _ h).not_ge a')
  exact ne (Prod.ext eq (c.symm.trans ((congrArg (fun k => S z k w) eq).trans c')))

theorem mass_one {s : ℝ} (hs : 2 < s) (z : Site) (hz : s ≤ length z) :
    (∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' label s z i)) = 1 := by
  rw [←measure_iUnion (disjoint s z) (fun i => (Set.to_countable _).measurableSet.preimage (by unfold WalkRestart.past; fun_prop))]
  apply (measure_congr _).trans (measure_univ (μ:=μ))
  apply eventuallyEq_set.mpr
  filter_upwards [ae_steps,DiscReturn.ae_returns hs z] with w steps visit
  refine iff_of_true ?_ trivial
  classical
  have exists_k : ∃ k, length (S z k w) ≤ s := by
    obtain ⟨k,h⟩ := visit
    exact ⟨k,by rw [←length_sq] at h; nlinarith [length_nonneg (S z k w)]⟩
  let k := Nat.find exists_k
  have atK : length (S z k w) ≤ s := Nat.find_spec exists_k
  have prior (i) (hi : i<k) : s < length (S z i w) := lt_of_not_ge (Nat.find_min exists_k hi)
  refine Set.mem_iUnion.mpr ⟨(k,S z k w),label_iff.mpr ⟨⟨atK,prior⟩,rfl,?_,by linarith⟩⟩
  cases eq : k with
  | zero => simp [S,Erdos1165.position_zero]; linarith
  | succ i =>
    have a := prior i (by omega)
    have b := (abs_le.mp (jump z i w (steps i))).1
    change s-1 ≤ length (S z (i+1) w); linarith

end
end InwardReturn

namespace TraceComparison
open MeasureTheory Set Filter PlanarExcursion RadialMarks RadialCounts AnnulusAccuracy LevelTrace
open scoped ENNReal Topology
noncomputable section

def model (h : Hop) := outcome h.inner h.middle h.outer h.inward
def loss (h : Hop) := error h.inner h.outer / model h
def cost (hs : List Hop) := (hs.map loss).sum

theorem model_pos (h : Hop) : 0 < model h := by
  have ip := h.positive
  have h1 := Real.log_lt_log (show 0<h.inner by linarith) (show h.inner<h.middle by linarith [h.innerGap])
  have h2 := Real.log_lt_log (show 0<h.middle by linarith [h.innerGap]) (show h.middle<h.outer by linarith [h.outerGap])
  have dp : 0 < Real.log h.outer-Real.log h.inner := by linarith
  unfold model outcome ideal
  cases h.inward <;> simp only [Bool.false_eq_true,if_false,if_true]
  · exact div_pos (by linarith) dp
  · apply sub_pos.mpr; exact (div_lt_one dp).mpr (by linarith)

/-- Inward and outward hops have an error controlled by the opposite gap
between logarithmic radii. -/
theorem loss_eq (h : Hop) :
    loss h = 8 / (h.inner * (if h.inward then Real.log h.outer-Real.log h.middle
      else Real.log h.middle-Real.log h.inner)) := by
  have ip := h.positive
  have hi := Real.log_lt_log (show 0<h.inner by linarith) (show h.inner<h.middle by linarith [h.innerGap])
  have ho := Real.log_lt_log (show 0<h.middle by linarith [h.innerGap]) (show h.middle<h.outer by linarith [h.outerGap])
  have d := sub_pos.mpr (hi.trans ho)
  unfold loss error model outcome ideal
  cases h.inward <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    field_simp [d.ne',(sub_pos.mpr hi).ne',(sub_pos.mpr ho).ne',show h.inner≠0 by linarith] <;> try ring

/-- A lower bound on the inner radius and both logarithmic spacings gives
one uniform comparison cost for all itineraries of the same maximal length. -/
theorem cost_of_spacing {r g : ℝ} (hr : 0<r) (hg : 0<g) (hs : List Hop)
    (radii : ∀ h ∈ hs, r ≤ h.inner)
    (gaps : ∀ h ∈ hs, g ≤ Real.log h.middle-Real.log h.inner ∧ g ≤ Real.log h.outer-Real.log h.middle) :
    cost hs ≤ (hs.length:ℝ) * (8/(r*g)) := by
  induction hs with
  | nil => simp [cost]
  | cons h hs ih =>
    have hi := radii h List.mem_cons_self
    have ⟨a,b⟩ := gaps h List.mem_cons_self
    have hp : loss h ≤ 8/(r*g) := by
      rw [loss_eq]
      apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hr hg)
      exact mul_le_mul hi (by split <;> assumption) hg.le (hr.le.trans hi)
    have tail := ih (fun h hh => radii h (List.mem_cons_of_mem _ hh)) (fun h hh => gaps h (List.mem_cons_of_mem _ hh))
    change loss h + cost hs ≤ ((h::hs).length:ℝ) * _
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith

end
end TraceComparison

namespace FactorialLadder
open MeasureTheory Set Filter PlanarExcursion RadialMarks AnnulusAccuracy RadialCounts LevelTrace TraceComparison
open scoped ENNReal Topology
noncomputable section

def radius (B : ℝ) (k : ℕ) : ℝ := B * (k.factorial:ℝ)^3

lemma base_le {B : ℝ} (b : 0 ≤ B) (k : ℕ) : B ≤ radius B k := by
  have f : (1:ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  unfold radius
  simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ f (n:=3)) b

lemma next (B : ℝ) (k : ℕ) : radius B (k+1) = radius B k * (k+1:ℝ)^3 := by
  simp [radius,Nat.factorial_succ,Nat.cast_add,Nat.cast_one]; ring

lemma gap {B : ℝ} (hB : 4 ≤ B) {k : ℕ} (hk : 1 ≤ k) :
    radius B k + 1 < radius B (k+1) := by
  have b := base_le (show 0 ≤ B by linarith) k
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  have g : 2 ≤ (k+1:ℝ)^3 := by nlinarith [sq_nonneg (k:ℝ),mul_nonneg (sq_nonneg (k:ℝ)) (show (0:ℝ) ≤ k by positivity)]
  rw [next]
  nlinarith [mul_nonneg (show 0 ≤ radius B k by linarith) (sub_nonneg.mpr g)]

def hop (B : ℝ) (hB : 4 ≤ B) (k : ℕ) (hk : 1 ≤ k) (b : Bool) : Hop where
  inner := radius B k
  middle := radius B (k+1)
  outer := radius B (k+2)
  inward := b
  positive := hB.trans (base_le (by linarith) k)
  innerGap := gap hB hk
  outerGap := gap hB (k:=k+1) (by omega)

lemma log_gap {B : ℝ} (b : 0 < B) (k : ℕ) :
    Real.log (radius B (k+1))-Real.log (radius B k) = 3*Real.log (k+1:ℝ) := by
  have p : 0 < radius B k := b.trans_le (base_le b.le k)
  rw [next, Real.log_mul p.ne' (by positivity),Real.log_pow]; push_cast; ring

/-- The ideal outward probability on the factorial ladder depends only on
the level. -/
lemma outward {B : ℝ} (b : 4 ≤ B) {k : ℕ} (hk : 1 ≤ k) :
    model (hop B b k hk false) = Real.log (k+1:ℝ)/(Real.log (k+1:ℝ)+Real.log (k+2:ℝ)) := by
  change (Real.log (radius B (k+1))-Real.log (radius B k)) /
    (Real.log (radius B (k+2))-Real.log (radius B k)) = _
  have l := log_gap (show 0<B by linarith) k
  have u := log_gap (show 0<B by linarith) (k+1)
  push_cast at u
  rw [show (k:ℝ)+1+1=k+2 by ring] at u
  rw [l,show Real.log (radius B (k+2))-Real.log (radius B k) =
    3*(Real.log (k+1:ℝ)+Real.log (k+2:ℝ)) by linarith]
  rw [mul_div_mul_left _ _ (by norm_num : (3:ℝ) ≠ 0)]

def uses (B : ℝ) (hB : 4 ≤ B) (h : Hop) : Prop := ∃ k hk b, h = hop B hB k hk b

theorem cost_bound {B : ℝ} (hB : 4 ≤ B) (hs : List Hop) (h : ∀ x ∈ hs, uses B hB x) :
    cost hs ≤ (hs.length:ℝ) * (8/(B*(3*Real.log 2))) := by
  have b : 0 < B := by linarith
  apply cost_of_spacing b (mul_pos (by norm_num) (Real.log_pos (by norm_num))) hs
  · intro x hx; obtain ⟨k,_,_,rfl⟩ := h x hx; exact base_le b.le k
  · intro x hx; obtain ⟨k,hk,d,rfl⟩ := h x hx
    change _ ≤ Real.log (radius B (k+1))-Real.log (radius B k) ∧
      _ ≤ Real.log (radius B ((k+1)+1))-Real.log (radius B (k+1))
    rw [log_gap b,log_gap b]
    have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
    constructor <;> apply mul_le_mul_of_nonneg_left _ (by norm_num) <;>
      apply Real.log_le_log (by norm_num) <;> push_cast <;> linarith

end
end FactorialLadder

namespace LadderRoutes
open MeasureTheory Set Filter PlanarExcursion RadialMarks LevelTrace TraceComparison FactorialLadder
open scoped ENNReal Topology
noncomputable section

/-- At index j the walk is at the middle radius B((j+2)!)^3. -/
def start (B : ℝ) (j : ℕ) := radius B (j+2)
def move (j : ℕ) (b : Bool) := if b then j-1 else j+1

def route (B : ℝ) (hB : 4 ≤ B) : ℕ → List Bool → List Hop
  | _, [] => []
  | j, b::bs => hop B hB (j+1) (by omega) b :: route B hB (move j b) bs

theorem length_route {B : ℝ} (hB : 4 ≤ B) (j : ℕ) (bs : List Bool) :
    (route B hB j bs).length = bs.length := by
  induction bs generalizing j with
  | nil => rfl
  | cons b bs ih => simp [route,ih]

theorem cost_route {B : ℝ} (hB : 4 ≤ B) (j : ℕ) (bs : List Bool) :
    cost (route B hB j bs) ≤ (bs.length:ℝ)*(8/(B*(3*Real.log 2))) := by
  rw [←length_route hB j bs]
  apply cost_bound
  induction bs generalizing j with
  | nil => simp [route]
  | cons b bs ih =>
    intro h hh
    rcases List.mem_cons.mp hh with rfl | ht
    · exact ⟨j+1,by omega,b,rfl⟩
    · exact ih _ _ ht

end
end LadderRoutes

namespace ForestWalk
open MeasureTheory Set PlanarExcursion RadialMarks LevelTrace TraceComparison
open FactorialLadder LadderRoutes RadialForests ForestWords ForestMass
open scoped ENNReal Topology
noncomputable section

def weight {B : ℝ} (hB : 4 ≤ B) (j : ℕ) (b : Bool) := model (hop B hB (j+1) (by omega) b)

namespace Journey
variable {B : ℝ} {hB : 4 ≤ B} {j k l : ℕ} {bs cs : List Bool} {p q : ℝ}

end Journey

end
end ForestWalk

namespace ReflectedLevels
open MeasureTheory Set PlanarExcursion RadialMarks LevelTrace RadialCounts AnnulusAccuracy
open TraceComparison FactorialLadder LadderRoutes ForestWalk
open scoped ENNReal Topology
noncomputable section

def record {B : ℝ} (hB : 4 ≤ B) (cap j : ℕ) (b : Bool) (z : Site) (i : ℕ × Site) : Set (Fin i.1 → Site) :=
  if j=cap then if b then InwardReturn.label (radius B (j+1)) z i else ∅
  else LevelTrace.label (hop B hB (j+1) (by omega) b) z i

def kernel {B : ℝ} (hB : 4 ≤ B) (cap : ℕ) : MarkedRestart.Kernel Site (ℕ × Site) (ℕ × Site) where
  time := fun _ _ i => i.1
  next := fun b s i => (move s.1 b,i.2)
  label := fun b s i => record hB cap s.1 b s.2 i
  meas := fun _ _ _ => (Set.to_countable _).measurableSet
  disj := by
    rintro ⟨j,z⟩ ⟨b,i⟩ ⟨c,l⟩ ne
    change Disjoint (WalkRestart.past i.1 ⁻¹' record hB cap j b z i) (WalkRestart.past l.1 ⁻¹' record hB cap j c z l)
    by_cases e : j=cap
    · cases b <;> cases c <;> simp only [record,e,if_true,Bool.false_eq_true,if_false,Set.preimage_empty,disjoint_empty,empty_disjoint]
      exact InwardReturn.disjoint _ z (fun eq => ne (congrArg (Prod.mk true) eq))
    · simp only [record,e,if_false]
      apply Set.disjoint_left.mpr; intro w hw hw'
      obtain ⟨⟨a,p⟩,atI,_⟩ := LevelTrace.label_iff.mp hw
      obtain ⟨⟨a',p'⟩,atL,_⟩ := LevelTrace.label_iff.mp hw'
      have rng := (hop B hB (j+1) (by omega) b).innerGap
      have rng' := (hop B hB (j+1) (by omega) b).outerGap
      obtain ⟨bit,time⟩ := LevelTrace.contact_unique (by linarith : (hop B hB (j+1) (by omega) b).inner < (hop B hB (j+1) (by omega) b).outer) a p a' p'
      exact ne (Prod.ext bit (Prod.ext time (atI.symm.trans ((congrArg (fun t => S z t w) time).trans atL))))

def idealW {B : ℝ} (hB : 4 ≤ B) (cap j : ℕ) (b : Bool) : ℝ :=
  if j=cap then if b then 1 else 0 else weight hB j b

def err (B : ℝ) : ℝ := 8/(B*(3*Real.log 2))

lemma err_nonneg {B : ℝ} (hB : 4 ≤ B) : 0 ≤ err B := by unfold err; positivity [show 0<B by linarith,Real.log_pos (by norm_num : (1:ℝ)<2)]

lemma ideal_nonneg {B : ℝ} (hB : 4 ≤ B) (cap j : ℕ) (b : Bool) : 0 ≤ idealW hB cap j b := by
  unfold idealW; split
  · split <;> positivity
  · exact (model_pos _).le

lemma next_valid {B : ℝ} (hB : 4 ≤ B) (cap j : ℕ) (b : Bool) (edge : b=true → 0<j)
    (z : Site) (i : ℕ × Site) (h : record hB cap j b z i ≠ ∅) : shell (start B (move j b)) i.2 := by
  by_cases e : j=cap
  · cases b with
    | false => simp [record,e] at h
    | true =>
      obtain ⟨v,hv⟩ := Set.nonempty_iff_ne_empty.mpr h
      simp only [record,e,if_true] at hv
      have eq : radius B (j+1) = start B (move j true) := by cases j <;> first | rfl | exact False.elim (by specialize edge rfl; omega)
      rw [←eq]; simpa only [e] using hv.2.2
  · obtain ⟨v,hv⟩ := Set.nonempty_iff_ne_empty.mpr h
    simp only [record,e,if_false] at hv
    have eq : dest (hop B hB (j+1) (by omega) b) = start B (move j b) := by
      cases b with
      | false => rfl
      | true => cases j <;> first | rfl | exact False.elim (by specialize edge rfl; omega)
    exact eq ▸ hv.2.2

lemma mass_bounds {B : ℝ} (hB : 4 ≤ B) (cap j : ℕ) (b : Bool) (z : Site) (hz : shell (start B j) z) :
    let p := idealW hB cap j b
    ENNReal.ofReal ((1-err B)*p) ≤ MarkedRestart.mass (kernel hB cap) stepLaw b (j,z) ∧
      MarkedRestart.mass (kernel hB cap) stepLaw b (j,z) ≤ ENNReal.ofReal ((1+err B)*p) := by
  change _ ≤ (∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' record hB cap j b z i)) ∧ (∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' record hB cap j b z i)) ≤ _
  have en := err_nonneg hB
  by_cases eq : j=cap
  · subst cap
    cases b with
    | false => simp [record,idealW]
    | true =>
      have g := gap hB (k:=j+1) (by omega)
      have s := base_le (show 0≤B by linarith) (j+1)
      have lower := hz.1
      change radius B (j+2)-1 ≤ _ at lower
      simp only [record,idealW,if_pos rfl,if_true,mul_one]
      rw [InwardReturn.mass_one (by linarith) z (by linarith)]
      exact ⟨by simpa using ENNReal.ofReal_le_ofReal (show 1-err B ≤ 1 by linarith),by simpa using ENNReal.ofReal_le_ofReal (show 1≤1+err B by linarith)⟩
  · let h := hop B hB (j+1) (by omega) b
    have hl : loss h ≤ err B := by simpa [h,cost,route,err] using cost_route hB j [b]
    have p := model_pos h
    have eps : error h.inner h.outer ≤ err B*model h := (div_le_iff₀ p).mp hl
    have a := abs_le.mp (accuracy h.positive (show h.inner<h.middle by linarith [h.innerGap]) (show h.middle<h.outer by linarith [h.outerGap]) hz)
    simp only [record,idealW,eq,if_false]
    rw [LevelTrace.mass_eq _ z hz]
    change ENNReal.ofReal ((1-err B)*model h) ≤ _ ∧ _ ≤ ENNReal.ofReal ((1+err B)*model h)
    constructor <;> apply ENNReal.ofReal_le_ofReal <;>
      cases eb : h.inward <;> simp [model,outcome,eb] at eps ⊢ <;> nlinarith [a.1,a.2]

end
end ReflectedLevels

namespace ReflectedWords
open MeasureTheory Set PlanarExcursion RadialMarks LevelTrace TraceComparison
open FactorialLadder LadderRoutes ForestWalk ReflectedLevels
open scoped ENNReal Topology
noncomputable section

def event {B : ℝ} (hB : 4 ≤ B) (cap j : ℕ) (bs : List Bool) (z : Site) : Set Path :=
  MarkedRestart.trace (kernel hB cap) bs.length bs.get (j,z)

def product (v : ℕ → Bool → ℝ) : ℕ → List Bool → ℝ
  | _, [] => 1
  | j, b::bs => v j b * product v (move j b) bs

def safe : ℕ → List Bool → Prop
  | _, [] => True
  | j,b::bs => (b=true → 0<j) ∧ safe (move j b) bs

theorem product_nonneg (v : ℕ → Bool → ℝ) (hv : ∀ j b, 0 ≤ v j b) (j : ℕ) (bs : List Bool) :
    0 ≤ product v j bs := by
  induction bs generalizing j with
  | nil => exact zero_le_one
  | cons b bs ih => exact mul_nonneg (hv j b) (ih _)

lemma measurable_event {B : ℝ} (hB : 4≤B) (cap j : ℕ) (bs : List Bool) (z : Site) : MeasurableSet (event hB cap j bs z) :=
  MarkedRestart.measurable_trace _ _ _ _

lemma disjoint_event {B : ℝ} (hB : 4≤B) (cap j : ℕ) (bs cs : List Bool) (eq : bs.length=cs.length) (ne : bs≠cs) (z : Site) :
    Disjoint (event hB cap j bs z) (event hB cap j cs z) := by
  induction bs generalizing cs j z with
  | nil => cases cs <;> simp_all
  | cons a bs ih =>
    cases cs with
    | nil => simp at eq
    | cons c cs =>
      apply Set.disjoint_left.mpr; intro w hw hw'
      obtain ⟨i,first,tail⟩ := Set.mem_iUnion.mp hw
      obtain ⟨l,first',tail'⟩ := Set.mem_iUnion.mp hw'
      have same : (a,i)=(c,l) := by
        by_contra d
        exact Set.disjoint_left.mp ((kernel hB cap).disj (j,z) d) first first'
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      exact Set.disjoint_left.mp (ih _ cs (by simpa using eq) (by simpa using ne) _) tail tail'

lemma finite_bounds {B : ℝ} (hB : 4≤B) (cap j : ℕ) (bs : List Bool) (ok : safe j bs)
    (z : Site) (hz : shell (start B j) z) :
    let Q := ENNReal.ofReal (product (idealW hB cap) j bs)
    (ENNReal.ofReal (1-err B))^bs.length * Q ≤ μ (event hB cap j bs z) ∧
      μ (event hB cap j bs z) ≤ (ENNReal.ofReal (1+err B))^bs.length * Q := by
  induction bs generalizing j z with
  | nil => simp [product,event,MarkedRestart.trace]
  | cons b bs ih =>
    let K := kernel hB cap
    let p := idealW hB cap j b
    let Q := ENNReal.ofReal (product (idealW hB cap) (move j b) bs)
    let lo := ENNReal.ofReal (1-err B)
    let hi := ENNReal.ofReal (1+err B)
    let mass := MarkedRestart.mass K stepLaw b (j,z)
    have dis : Pairwise (fun i l : ℕ × Site => Disjoint (WalkRestart.past i.1 ⁻¹' record hB cap j b z i)
        (WalkRestart.past l.1 ⁻¹' record hB cap j b z l)) :=
      fun i l ne => K.disj (j,z) (show (b,i)≠(b,l) from fun e => ne (Prod.mk.inj e).2)
    have step := WalkRestart.after_stopping_bounds stepLaw (fun i : ℕ × Site => i.1) (record hB cap j b z)
      (fun i => event hB cap (move j b) bs i.2) (fun _ => (Set.to_countable _).measurableSet)
      (fun _ => measurable_event _ _ _ _ _) dis (lo^bs.length*Q) (hi^bs.length*Q)
      (fun i nonempty => ih _ ok.2 i.2 (next_valid hB cap j b ok.1 z i nonempty))
    have mb := mass_bounds hB cap j b z hz
    dsimp only at mb
    rw [ENNReal.ofReal_mul' (ideal_nonneg hB cap j b),ENNReal.ofReal_mul' (ideal_nonneg hB cap j b)] at mb
    have lower : (lo*ENNReal.ofReal p)*(lo^bs.length*Q) ≤ μ (event hB cap j (b::bs) z) :=
      (mul_le_mul_of_nonneg_right mb.1 (by positivity)).trans step.1
    have upper : μ (event hB cap j (b::bs) z) ≤ (hi*ENNReal.ofReal p)*(hi^bs.length*Q) :=
      step.2.trans (mul_le_mul_of_nonneg_right mb.2 (by positivity))
    dsimp only
    simp only [List.length_cons,pow_succ,product,ENNReal.ofReal_mul (ideal_nonneg hB cap j b)]
    exact ⟨by convert lower using 1 <;> dsimp [lo,p,Q] <;> ac_rfl,by convert upper using 1 <;> dsimp [hi,p,Q] <;> ac_rfl⟩

theorem bounds {B : ℝ} (hB : 4≤B) (e : err B ≤ 1) (cap j : ℕ) (bs : List Bool) (ok : safe j bs)
    (z : Site) (hz : shell (start B j) z) :
    let Q := product (idealW hB cap) j bs
    (1-(bs.length:ℝ)*err B)*Q ≤ μ.real (event hB cap j bs z) ∧
      μ.real (event hB cap j bs z) ≤ Real.exp ((bs.length:ℝ)*err B)*Q := by
  obtain ⟨a,b⟩ := finite_bounds hB cap j bs ok z hz
  have lo := ENNReal.toReal_mono (measure_ne_top _ _) a
  have hi := ENNReal.toReal_mono (by finiteness) b
  have p := product_nonneg _ (ideal_nonneg hB cap) j bs
  have en := err_nonneg hB
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal p,
    ENNReal.toReal_ofReal (sub_nonneg.mpr e),ENNReal.toReal_ofReal (by linarith : 0≤1+err B)] at lo hi
  have bern := one_add_mul_le_pow (a:= -(err B)) (by linarith) bs.length
  have upper : (1+err B)^bs.length ≤ Real.exp ((bs.length:ℝ)*err B) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (err B)]) _
  exact ⟨(mul_le_mul_of_nonneg_right (by simpa [sub_eq_add_neg] using bern) p).trans lo,
    hi.trans (mul_le_mul_of_nonneg_right upper p)⟩

end
end ReflectedWords

namespace ManyExcursions
open MeasureTheory Set PlanarExcursion RadialMarks LevelTrace TraceComparison
open FactorialLadder LadderRoutes ForestWalk ReflectedLevels ReflectedWords RadialForests ForestWords ForestMass
open scoped ENNReal Topology
noncomputable section

def finish : ℕ → List Bool → ℕ
  | j,[] => j
  | j,b::bs => finish (move j b) bs

structure Eval (v : ℕ → Bool → ℝ) (j : ℕ) (bs : List Bool) (k : ℕ) (p : ℝ) : Prop where
  allowed : safe j bs
  endAt : finish j bs = k
  mass : product v j bs = p

namespace Eval
variable {v : ℕ → Bool → ℝ} {j k l : ℕ} {p q : ℝ} {b : Bool} {bs cs : List Bool}

theorem nil (j : ℕ) : Eval v j [] j 1 := ⟨trivial,rfl,rfl⟩
theorem cons (edge : b=true → 0<j) (h : Eval v (move j b) bs k p) : Eval v j (b::bs) k (v j b*p) :=
  ⟨⟨edge,h.allowed⟩,h.endAt,congrArg (v j b * ·) h.mass⟩

theorem append (h : Eval v j bs k p) (g : Eval v k cs l q) : Eval v j (bs++cs) l (p*q) := by
  induction bs generalizing j p with
  | nil =>
    obtain ⟨_,e,w⟩ := h; change j=k at e; change 1=p at w
    subst k; subst p; simpa using g
  | cons b bs ih =>
    obtain ⟨⟨edge,allowed⟩,endAt,mass⟩ := h
    change v j b * product v (move j b) bs = p at mass
    subst p
    simpa only [List.cons_append,mul_assoc] using (Eval.cons edge (ih ⟨allowed,endAt,rfl⟩))

theorem loops {α : Type} (bits : α → List Bool) (w : α → ℝ) (j : ℕ)
    (h : ∀ x, Eval v j (bits x) j (w x)) (xs : List α) : Eval v j (xs.flatMap bits) j ((xs.map w).prod) := by
  induction xs with
  | nil => exact Eval.nil j
  | cons x xs ih => exact (h x).append ih

theorem tree (v : ℕ → Bool → ℝ) (j : ℕ) (counts : List ℕ) (t : Tree counts) :
    Eval v (j+counts.length) (body counts t) (j+counts.length+1)
      (value (fun i => v (j+i) false) (fun i => v (j+i) true) counts t) := by
  have outward (k) : Eval v k [false] (k+1) (v k false) := by
    simpa [move] using (@Eval.cons v k (k+1) 1 false [] (by simp) (Eval.nil (k+1)))
  induction counts with
  | nil => exact outward j
  | cons k tail ih =>
    let s := j+tail.length+1
    have child (x : Tree tail) : Eval v s (code tail x) s
        (v s true * value (fun i => v (j+i) false) (fun i => v (j+i) true) tail x) :=
      Eval.cons (by dsimp [s]; omega) (ih x)
    exact (loops _ _ s child t).append (outward s)

end Eval

def cap (j : ℕ) (counts : List ℕ) := j+counts.length+1

def probability {B : ℝ} (hB : 4 ≤ B) (j : ℕ) (counts : List ℕ) (m : ℕ) : ℝ :=
  let v := idealW hB (cap j counts)
  (multiplicity counts m:ℝ) * predicted (fun i => v (j+i) false) (fun i => v (j+i) true) counts m

def event {B : ℝ} (hB : 4 ≤ B) (j : ℕ) (counts : List ℕ) (m : ℕ) (z : Site) : Set Path :=
  ⋃ bs ∈ ForestConcatenation.words counts m, ReflectedWords.event hB (cap j counts) (cap j counts) bs z

lemma forest_eval {B : ℝ} (hB : 4 ≤ B) (j : ℕ) (counts : List ℕ) (m : ℕ)
    (f : List (Tree counts)) (hf : f ∈ forests counts m) :
    let v := idealW hB (cap j counts)
    Eval v (cap j counts) (ForestConcatenation.bits counts f) (cap j counts)
      (predicted (fun i => v (j+i) false) (fun i => v (j+i) true) counts m) := by
  dsimp only
  let s := cap j counts
  let v := idealW hB s
  let val := value (fun i => v (j+i) false) (fun i => v (j+i) true) counts
  have child (t : Tree counts) : Eval v s (code counts t) s (val t) := by
    have h := @Eval.cons v s s (val t) true (body counts t) (by dsimp [s,cap]; omega) (Eval.tree v j counts t)
    simpa only [code,v,idealW,if_pos rfl,if_true,one_mul] using h
  have all := Eval.loops (code counts) val s child f
  have eq := forest_value (fun i => v (j+i) false) (fun i => v (j+i) true) counts m f hf
  change (f.map val).prod = _ at eq
  rw [eq] at all
  exact all

lemma err_le_one {B : ℝ} (hB : 4 ≤ B) : err B ≤ 1 := by
  have l := Real.log_two_gt_d9
  unfold err
  apply (div_le_one (by positivity [show 0<B by linarith,show 0<Real.log 2 by linarith])).mpr
  nlinarith [mul_le_mul_of_nonneg_right hB (show 0≤3*Real.log 2 by linarith)]

/-- Comparison with the product of the negative-binomial transition masses,
starting with m outer excursions and reflecting at the outer level. -/
theorem profile_bounds {B : ℝ} (hB : 4 ≤ B) (j : ℕ) (counts : List ℕ) (m : ℕ)
    (z : Site) (hz : shell (start B (cap j counts)) z) :
    let δ := (2*(m+counts.sum):ℕ)*err B
    (1-δ)*probability hB j counts m ≤ μ.real (event hB j counts m z) ∧
      μ.real (event hB j counts m z) ≤ Real.exp δ*probability hB j counts m := by
  let A := ForestConcatenation.words counts m
  let s := cap j counts
  let v := idealW hB s
  let M := predicted (fun i => v (j+i) false) (fun i => v (j+i) true) counts m
  let N := 2*(m+counts.sum)
  have word (bs : List Bool) (h : bs ∈ A) : bs.length=N ∧ safe s bs ∧ product v s bs=M := by
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
    have ev := forest_eval hB j counts m f hf
    exact ⟨ForestConcatenation.bits_length counts m f hf,ev.allowed,ev.mass⟩
  have dis : (↑A : Set (List Bool)).PairwiseDisjoint (fun bs => ReflectedWords.event hB s s bs z) :=
    fun bs hb cs hc ne => ReflectedWords.disjoint_event hB s s bs cs ((word _ hb).1.trans (word _ hc).1.symm) ne z
  have split : μ.real (event hB j counts m z) = ∑ bs ∈ A, μ.real (ReflectedWords.event hB s s bs z) :=
    measureReal_biUnion_finset dis (fun bs _ => ReflectedWords.measurable_event _ _ _ _ _)
  have point (bs) (hb : bs ∈ A) : (1-(N:ℝ)*err B)*M ≤ μ.real (ReflectedWords.event hB s s bs z) ∧
      μ.real (ReflectedWords.event hB s s bs z) ≤ Real.exp ((N:ℝ)*err B)*M := by
    have h := ReflectedWords.bounds hB (err_le_one hB) s s bs (word _ hb).2.1 z hz
    change (1-(bs.length:ℝ)*err B)*product v s bs ≤ _ ∧ _ ≤ Real.exp ((bs.length:ℝ)*err B)*product v s bs at h
    simpa only [(word _ hb).1,(word _ hb).2.2] using h
  have lo := Finset.sum_le_sum (s:=A) fun bs hb => (point bs hb).1
  have hi := Finset.sum_le_sum (s:=A) fun bs hb => (point bs hb).2
  simp only [←split,Finset.sum_const,nsmul_eq_mul] at lo hi
  simpa [A,N,M,v,s,probability,ForestConcatenation.words_card,mul_left_comm,mul_comm,mul_assoc] using And.intro lo hi

end
end ManyExcursions

namespace ForestPrefixes
open Set PlanarExcursion RadialForests ForestWords ForestConcatenation ReflectedLevels
noncomputable section

def balance (xs : List Bool) : ℤ := (xs.map (fun b => if b then (1:ℤ) else -1)).sum

private lemma bal_append (a b : List Bool) : balance (a++b)=balance a+balance b := by simp [balance]

def balanced (xs : List Bool) := balance xs=0 ∧ ∀ i, 0 ≤ balance (xs.take i)
def primitive (xs : List Bool) := 0 < xs.length ∧ balance xs=0 ∧ ∀ i, 0 < i → i < xs.length → 0 < balance (xs.take i)

private lemma balanced_append {a b : List Bool} (ha : balanced a) (hb : balanced b) : balanced (a++b) := by
  refine ⟨by rw [bal_append,ha.1,hb.1]; norm_num,fun i => ?_⟩
  rw [List.take_append,bal_append]; exact add_nonneg (ha.2 _) (hb.2 _)

private lemma weak {xs : List Bool} (h : primitive xs) : balanced xs := by
  refine ⟨h.2.1,fun i => ?_⟩
  by_cases n : i=0
  · subst i; simp [balance]
  by_cases big : xs.length ≤ i
  · rw [List.take_of_length_le big,h.2.1]
  · exact (h.2.2 i (by omega) (by omega)).le

private lemma wrap (xs : List Bool) (h : balanced xs) : primitive (true::(xs++[false])) := by
  refine ⟨by simp,?_,fun i pos len => ?_⟩
  · change 1+balance (xs++[false])=0
    rw [bal_append,h.1]; norm_num [balance]
  · cases i with
    | zero => omega
    | succ i =>
      have le : i ≤ xs.length := by simp at len; omega
      simp only [List.take_succ_cons,List.take_append_of_le_length le]
      change 0 < 1+balance (xs.take i)
      linarith [h.2 i]

theorem primitive_code (counts : List ℕ) (t : Tree counts) : primitive (code counts t) := by
  induction counts with
  | nil => exact wrap [] ⟨rfl,by simp [balance]⟩
  | cons k tail ih =>
    apply wrap
    change balanced (t.flatMap (code tail))
    induction t with
    | nil => exact ⟨rfl,by simp [balance]⟩
    | cons x xs tail => exact balanced_append (weak (ih x)) tail

private lemma primitive_eq {a b : List Bool} (h : a<+:b) (ha : primitive a) (hb : primitive b) : a=b := by
  apply h.eq_of_length
  by_contra ne
  have pos := hb.2.2 a.length ha.1 (lt_of_le_of_ne h.length_le ne)
  rw [←List.prefix_iff_eq_take.mp h,ha.2.1] at pos
  omega

private lemma comparable {a b c : List Bool} (h : a<+:c) (g : b<+:c) : (a<+:b) ∨ (b<+:a) := by
  have ha := List.prefix_iff_eq_take.mp h
  have hb := List.prefix_iff_eq_take.mp g
  rcases le_total a.length b.length with le | le
  · exact Or.inl (ha.symm ▸ hb.symm ▸ List.take_prefix_take_left (l:=c) le)
  · exact Or.inr (hb.symm ▸ ha.symm ▸ List.take_prefix_take_left (l:=c) le)

theorem same_if_prefix {cs ds : List ℕ} (f : List (Tree cs)) (g : List (Tree ds)) (len : f.length=g.length)
    (h : bits cs f <+: bits ds g) : bits cs f=bits ds g := by
  induction f generalizing g with
  | nil => cases g <;> simp_all [bits]
  | cons x xs ih =>
    cases g with
    | nil => simp at len
    | cons y ys =>
      change code cs x ++ bits cs xs <+: code ds y ++ bits ds ys at h
      have lhs : code cs x <+: code ds y ++ bits ds ys := (List.prefix_append _ _).trans h
      have rhs : code ds y <+: code ds y ++ bits ds ys := List.prefix_append _ _
      have eq : code cs x=code ds y := by
        rcases comparable lhs rhs with p | p
        · exact primitive_eq p (primitive_code cs x) (primitive_code ds y)
        · exact (primitive_eq p (primitive_code ds y) (primitive_code cs x)).symm
      rw [eq] at h
      exact congrArg₂ List.append eq (ih ys (by simpa using len) ((List.prefix_append_right_inj _).mp h))

private lemma separate {B : ℝ} (hB : 4 ≤ B) (cap j : ℕ) (a b : List Bool) (na : ¬a<+:b) (nb : ¬b<+:a) (z : Site) :
    Disjoint (ReflectedWords.event hB cap j a z) (ReflectedWords.event hB cap j b z) := by
  induction a generalizing b j z with
  | nil => simp at na
  | cons x xs ih =>
    cases b with
    | nil => simp at nb
    | cons y ys =>
      apply Set.disjoint_left.mpr; intro w h g
      obtain ⟨i,head,tail⟩ := Set.mem_iUnion.mp h
      obtain ⟨l,head',tail'⟩ := Set.mem_iUnion.mp g
      have same : (x,i)=(y,l) := by by_contra ne; exact Set.disjoint_left.mp ((kernel hB cap).disj (j,z) ne) head head'
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      exact Set.disjoint_left.mp (ih _ ys (by simpa using na) (by simpa using nb) _) tail tail'

theorem disjoint_profiles {B : ℝ} (hB : 4 ≤ B) (j m : ℕ) {cs ds : List ℕ} (ht : cs.length=ds.length) (ne : cs≠ds) (z : Site) :
    Disjoint (ManyExcursions.event hB j cs m z) (ManyExcursions.event hB j ds m z) := by
  apply Set.disjoint_left.mpr; intro w h g
  obtain ⟨a,h⟩ := Set.mem_iUnion.mp h; obtain ⟨ha,wa⟩ := Set.mem_iUnion.mp h
  obtain ⟨b,g⟩ := Set.mem_iUnion.mp g; obtain ⟨hb,wb⟩ := Set.mem_iUnion.mp g
  have n : a≠b := by rintro rfl; exact ne (DistinctProfiles.unique ht ha hb)
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨t,hh,rfl⟩ := Finset.mem_image.mp hb
  have size := (roots hf).trans (roots hh).symm
  have e : ManyExcursions.cap j cs=ManyExcursions.cap j ds := by simp [ManyExcursions.cap,ht]
  rw [←e] at wb
  exact Set.disjoint_left.mp (separate hB _ _ _ _ (fun a => n (same_if_prefix f t size a)) (fun b => n (same_if_prefix t f size.symm b).symm) z) wa wb

end
end ForestPrefixes

namespace BranchEntropy
open Real Filter
open scoped Topology
noncomputable section

def mass (m k : ℕ) (u : ℝ) : ℝ := ((m+k-1).choose k:ℝ)*u^m*(1-u)^k

def penalty (m k u : ℝ) := m*log ((m/(m+k))/u) + k*log ((k/(m+k))/(1-u))

def correction (m k : ℕ) := log (Stirling.stirlingSeq (m+k)) - log (Stirling.stirlingSeq m) - log (Stirling.stirlingSeq k)

lemma choose_relation {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ((m+k-1).choose k:ℝ) = (m:ℝ)/(m+k)*((m+k).choose k:ℝ) := by
  have eq := Nat.choose_mul_succ_eq (m+k-1) k
  rw [show m+k-1+1=m+k by omega,show m+k-k=m by omega] at eq
  have e : ((m+k-1).choose k:ℝ)*((m:ℝ)+k)=((m+k).choose k:ℝ)*m := by exact_mod_cast eq
  have pos : 0 < (m:ℝ)+k := by positivity
  field_simp; linarith

lemma factorial_log {n : ℕ} (h : 0 < n) :
    log n.factorial = n*log n - n + (1/2)*log (2*n) + log (Stirling.stirlingSeq n) := by
  rw [Stirling.log_stirlingSeq_formula,log_div (by positivity) (exp_pos _).ne',log_exp]
  ring

lemma choose_log (m k : ℕ) :
    log ((m+k).choose k) = log (m+k).factorial - log m.factorial - log k.factorial := by
  have h : ((m+k).choose k:ℝ)*(m.factorial:ℝ)*(k.factorial:ℝ)=(m+k).factorial := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial m k
  have pos : 0 < (m+k).choose k := Nat.choose_pos (by omega)
  have eq := congrArg log h
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at eq
  linarith

theorem log_mass {m k : ℕ} (hm : 0 < m) (hk : 0 < k) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    log (mass m k u) =
      log ((m:ℝ)/(m+k)) + (1/2)*(log (2*((m:ℝ)+k))-log (2*m)-log (2*k)) +
      correction m k - penalty m k u := by
  have pos : 0 < (m+k).choose k := Nat.choose_pos (by omega)
  have tot : 0 < (m:ℝ)+k := by positivity
  have up : 0 < 1-u := by linarith
  rw [mass,choose_relation hm,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,choose_log,
    factorial_log (by omega : 0 < m+k),factorial_log hm,factorial_log hk]
  unfold correction penalty
  simp only [Nat.cast_add]
  have mpos : 0 < (m:ℝ) := by exact_mod_cast hm
  have kpos : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [log_div (div_pos mpos tot).ne' hu.ne',log_div (div_pos kpos tot).ne' up.ne',log_div mpos.ne' tot.ne',log_div kpos.ne' tot.ne']
  ring

/-- The combined Stirling correction converges to a constant when both
generation sizes diverge. -/
theorem correction_limit (m k : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hk : Tendsto k atTop atTop) :
    Tendsto (fun n => correction (m n) (k n)) atTop (𝓝 (-log (√π))) := by
  have logS := (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi
  have add : Tendsto (fun n => m n+k n) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_right _ _) hm
  simpa [correction] using ((logS.comp add).sub (logS.comp hm)).sub (logS.comp hk)

end
end BranchEntropy

namespace BernoulliEntropy
open Real Set BranchEntropy
noncomputable section

def kl (u x : ℝ) := x*(log x-log u) + (1-x)*(log (1-x)-log (1-u))
def slope (u x : ℝ) := (log x-log u) - (log (1-x)-log (1-u))

lemma derivative (u : ℝ) {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    HasDerivAt (kl u) (slope u x) x := by
  have h := (hasDerivAt_id x).mul ((Real.hasDerivAt_log hx.ne').sub_const (log u))
  have h' := (hasDerivAt_id x).const_sub 1
  have d := h'.mul ((h'.log (by linarith : 1-x≠0)).sub_const (log (1-u)))
  convert! h.add d using 1 <;> try rfl
  unfold slope
  simp only [id_eq,one_mul,neg_one_mul]
  field_simp [hx.ne',show 1-x≠0 by linarith] <;> ring

lemma slope_derivative (u : ℝ) {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    HasDerivAt (slope u) (1/(x*(1-x))) x := by
  have a := (Real.hasDerivAt_log hx.ne').sub_const (log u)
  have b := (((hasDerivAt_id x).const_sub 1).log (by linarith : 1-x≠0)).sub_const (log (1-u))
  convert! a.sub b using 1 <;> try rfl
  simp only [id_eq]
  field_simp [hx.ne',show 1-x≠0 by linarith] <;> ring

private lemma quadratic_right {u x : ℝ} (hu : 0<u) (h : u<x) (hx : x<1) :
    ∃ z ∈ Ioo u x, kl u x = (x-u)^2/(2*z*(1-z)) := by
  have d (y) (lo : u≤y) (hi : y≤x) := derivative u (hu.trans_le lo) (hi.trans_lt hx)
  have q (y : ℝ) : HasDerivAt (fun t : ℝ => (t-u)^2) (2*(y-u)) y := by
    convert! (((hasDerivAt_id y).sub_const u).pow 2) using 1 <;> first | rfl | simp
  obtain ⟨y,hy,eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (kl u) (slope u) h
    (fun y hy => (d y hy.1 hy.2).continuousAt.continuousWithinAt)
    (fun y hy => d y hy.1.le hy.2.le) (fun t : ℝ => (t-u)^2) (fun t => 2*(t-u))
    (by fun_prop) (fun t _ => q t)
  have dd (z) (lo : u≤z) (hi : z≤y) := slope_derivative u (hu.trans_le lo) (hi.trans_lt (hy.2.trans hx))
  obtain ⟨z,hz,eq'⟩ := exists_hasDerivAt_eq_slope (slope u) (fun t => 1/(t*(1-t))) hy.1
    (fun z hz => (dd z hz.1 hz.2).continuousAt.continuousWithinAt) (fun z hz => dd z hz.1.le hz.2.le)
  have zs : 0<z := hu.trans hz.1
  have zt : 0<1-z := by linarith [hz.2,hy.2]
  have pos := sub_pos.mpr hy.1
  simp [slope] at eq'
  have zz : slope u y = (y-u)/(z*(1-z)) := by
    unfold slope
    field_simp [pos.ne',zs.ne',zt.ne'] at eq' ⊢
    linarith
  have same : kl u u=0 := by simp [kl]
  rw [same,sub_zero,sub_self,zero_pow (by decide : 2≠0),sub_zero,zz] at eq
  refine ⟨z,⟨hz.1,hz.2.trans hy.2⟩,?_⟩
  field_simp [zs.ne',zt.ne'] at eq ⊢
  nlinarith only [eq]

theorem quadratic {u x : ℝ} (hu : 0<u) (hu' : u<1) (hx : 0<x) (hx' : x<1) :
    ∃ z ∈ uIcc u x, kl u x = (x-u)^2/(2*z*(1-z)) := by
  rcases lt_trichotomy u x with h | rfl | h
  · obtain ⟨z,hz,eq⟩ := quadratic_right hu h hx'
    exact ⟨z,by rw [uIcc_of_le h.le]; exact ⟨hz.1.le,hz.2.le⟩,eq⟩
  · exact ⟨u,by simp,by simp [kl]⟩
  · obtain ⟨z,hz,eq⟩ := quadratic_right (u:=1-u) (x:=1-x) (by linarith) (by linarith) (by linarith)
    refine ⟨1-z,by rw [uIcc_of_ge h.le]; constructor <;> linarith [hz.1,hz.2],?_⟩
    have sym : kl u x = kl (1-u) (1-x) := by simp [kl,add_comm]
    rw [sym,eq]; ring

end
end BernoulliEntropy

namespace BranchDeviation
open Real Set Filter BranchEntropy BernoulliEntropy
open scoped Topology
noncomputable section

def size (m k : ℕ) : ℝ := (m:ℝ)+k
def share (m k : ℕ) := (m:ℝ)/size m k

private lemma normalized {m k : ℕ} (hm : 0 < m) (hk : 0 < k) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    log (mass m k u) =
      -(1/2)*log (size m k) + (1/2)*(log (share m k)-log (1-share m k)-log 2) +
      correction m k - size m k*kl u (share m k) := by
  have a : 0 < (m:ℝ) := by exact_mod_cast hm
  have b : 0 < (k:ℝ) := by exact_mod_cast hk
  have t : 0 < size m k := add_pos a b
  have sh : 0 < share m k := div_pos a t
  have fh := div_pos b t
  have q : 1 - share m k = (k:ℝ)/size m k := by unfold share size; field_simp; ring
  have ma : size m k * share m k=m := by unfold share; field_simp
  have ka : size m k * (1-share m k)=k := by rw [q]; field_simp
  have pen : penalty m k u = size m k*kl u (share m k) := by
    unfold kl
    rw [mul_add,←mul_assoc,ma,←mul_assoc,ka,q]
    change (m:ℝ)*log (share m k/u) + (k:ℝ)*log (((k:ℝ)/size m k)/(1-u)) = _
    rw [log_div sh.ne' hu.ne',log_div fh.ne' (sub_pos.mpr hu').ne']
  rw [log_mass hm hk hu hu',pen,q]
  change log (share m k) + (1/2)*(log (2*size m k)-log (2*(m:ℝ))-log (2*(k:ℝ))) + _ - _ = _
  rw [log_mul (by norm_num : (2:ℝ)≠0) t.ne',log_mul (by norm_num : (2:ℝ)≠0) a.ne',
    log_mul (by norm_num : (2:ℝ)≠0) b.ne',share,log_div a.ne' t.ne',log_div b.ne' t.ne']
  ring

private def point (u x : ℝ) : ℝ :=
  if h : (0 < u ∧ u < 1) ∧ (0 < x ∧ x < 1) then Classical.choose (quadratic h.1.1 h.1.2 h.2.1 h.2.2) else min u x

private lemma point_mem (u x : ℝ) : point u x ∈ uIcc u x := by
  unfold point; split
  next h => exact (Classical.choose_spec (quadratic h.1.1 h.1.2 h.2.1 h.2.2)).1
  next => exact ⟨le_rfl,(min_le_left _ _).trans (le_max_left _ _)⟩

private lemma point_eq {u x : ℝ} (h : (0 < u ∧ u < 1) ∧ (0 < x ∧ x < 1)) :
    kl u x = (x-u)^2/(2*point u x*(1-point u x)) := by
  simpa [point,h] using (Classical.choose_spec (quadratic h.1.1 h.1.2 h.2.1 h.2.2)).2

/-- For near-balanced generations, the logarithmic prefactor contributes
half of the population exponent and the quadratic deviation contributes twice
its normalized cost. All logarithms are natural. -/
theorem exponent (m k : ℕ → ℕ) (u : ℕ → ℝ) {d A : ℝ}
    (hm : Tendsto m atTop atTop) (hk : Tendsto k atTop atTop)
    (hx : Tendsto (fun n => share (m n) (k n)) atTop (𝓝 (1/2:ℝ)))
    (hu : Tendsto u atTop (𝓝 (1/2:ℝ)))
    (growth : Tendsto (fun n => log (size (m n) (k n))/log (n:ℝ)) atTop (𝓝 d))
    (tilt : Tendsto (fun n => size (m n) (k n)*(share (m n) (k n)-u n)^2/log (n:ℝ)) atTop (𝓝 A)) :
    Tendsto (fun n => log (mass (m n) (k n) (u n))/log (n:ℝ)) atTop (𝓝 (-(d/2+2*A))) := by
  let x := fun n => share (m n) (k n)
  let z := fun n => point (u n) (x n)
  have hz : Tendsto z atTop (𝓝 (1/2:ℝ)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun n => min (u n) (x n)) (h:=fun n => max (u n) (x n))
      (by simpa using hu.min hx) (by simpa using hu.max hx)
    · exact fun n => (point_mem _ _).1
    · exact fun n => (point_mem _ _).2
  have logtop : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have invlog := tendsto_inv_atTop_zero.comp logtop
  have lx := (Real.continuousAt_log (by norm_num : (1/2:ℝ)≠0)).tendsto.comp hx
  have ly := (Real.continuousAt_log (by norm_num : 1-(1/2:ℝ)≠0)).tendsto.comp ((tendsto_const_nhds (x:=(1:ℝ))).sub hx)
  have small := (((tendsto_const_nhds (x:=(1/2:ℝ))).mul ((lx.sub ly).sub (tendsto_const_nhds (x:=log 2)))).add (correction_limit m k hm hk)).mul invlog
  have dev := tilt.div (((tendsto_const_nhds (x:=(2:ℝ))).mul hz).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub hz)) (by norm_num)
  have final := (((tendsto_const_nhds (x:= -(1/2:ℝ))).mul growth).add small).sub dev
  apply Tendsto.congr' _ (by convert final using 2 <;> ring)
  filter_upwards [hm.eventually (eventually_ge_atTop 1),hk.eventually (eventually_ge_atTop 1),
    hu.eventually (Ioo_mem_nhds (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)),
    hx.eventually (Ioo_mem_nhds (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1))] with n mp kp up xp
  change -(1/2)*(log (size (m n) (k n))/log (n:ℝ)) + ((1/2)*(log (x n)-log (1-x n)-log 2)+correction (m n) (k n))*(log (n:ℝ))⁻¹ -
    (size (m n) (k n)*(x n-u n)^2/log (n:ℝ))/(2*z n*(1-z n)) = _
  rw [normalized (by omega) (by omega) up.1 up.2,point_eq (u:=u n) (x:=x n) ⟨up,xp⟩]
  dsimp [x,z]; ring

end
end BranchDeviation

namespace ManyAvoidance
open MeasureTheory Set PlanarExcursion RadialMarks LevelTrace TraceComparison
open FactorialLadder LadderRoutes ReflectedLevels ReflectedWords RadialForests ForestWords ManyExcursions
open PointHitting (length)
noncomputable section

lemma before {B : ℝ} (hB : 4 ≤ B) (cap j : ℕ) (b : Bool) (z : Site) (w : Path)
    {i : ℕ × Site} (h : w ∈ WalkRestart.past i.1 ⁻¹' record hB cap j b z i) :
    S z i.1 w = i.2 ∧ ∀ k < i.1, B ≤ length (S z k w) := by
  have rad := base_le (show 0≤B by linarith) (j+1)
  by_cases e : j=cap
  · subst cap
    cases b with
    | false => simp [record] at h
    | true =>
      simp only [record,if_true] at h
      obtain ⟨⟨_,pre⟩,eq,_⟩ := InwardReturn.label_iff.mp h
      exact ⟨eq,fun k hk => rad.trans (pre k hk).le⟩
  · simp only [record,e,if_false] at h
    obtain ⟨⟨_,pre⟩,eq,_⟩ := LevelTrace.label_iff.mp h
    exact ⟨eq,fun k hk => rad.trans (pre k hk).1.le⟩

lemma positive_time {B : ℝ} (hB : 4 ≤ B) (cap j : ℕ) (b : Bool) (z : Site) (w : Path)
    (hz : shell (start B j) z) {i : ℕ × Site} (h : w ∈ WalkRestart.past i.1 ⁻¹' record hB cap j b z i) : 0 < i.1 := by
  by_contra! nonpos
  have zero : i.1=0 := by omega
  have startLo := hz.1
  have startHi := hz.2
  have innerGap := gap hB (k:=j+1) (by omega)
  have outerGap := gap hB (k:=j+2) (by omega)
  change radius B (j+2)-1 ≤ length z at startLo
  change length z ≤ radius B (j+2)+1 at startHi
  by_cases e : j=cap
  · subst cap; cases b with
    | false => simp [record] at h
    | true =>
      simp only [record,if_true] at h
      have a := (InwardReturn.label_iff.mp h).1.1
      rw [zero] at a; simp [S,Erdos1165.position_zero] at a
      linarith
  · simp only [record,e,if_false] at h
    have a := (LevelTrace.label_iff.mp h).1.1
    rw [zero] at a
    cases b <;> simp [hop,hit,S,Erdos1165.position_zero] at a <;> linarith

def ticks (n : ℕ) (ts : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => n+ts i

end
end ManyAvoidance

namespace OuterPassages
open MeasureTheory Set PlanarExcursion RadialMarks FactorialLadder LadderRoutes RadialForests
open ForestWords ForestConcatenation ManyExcursions ManyAvoidance
open PointHitting (length)
noncomputable section

def boundary {counts : List ℕ} (f : List (Tree counts)) (q : ℕ) := (bits counts (f.take q)).length

private lemma finish_append (j : ℕ) (a b : List Bool) : finish j (a++b) = finish (finish j a) b := by
  induction a generalizing j with
  | nil => rfl
  | cons x xs ih => exact ih _

private lemma whole (j : ℕ) (counts : List ℕ) (f : List (Tree counts)) :
    finish (cap j counts) (bits counts f) = cap j counts := by
  induction f with
  | nil => rfl
  | cons x xs ih =>
    change finish _ (code counts x ++ bits counts xs) = _
    rw [finish_append]
    have h := (Eval.tree (fun _ _ => 1) j counts x).endAt
    change finish (finish (j+counts.length) (body counts x)) _ = _
    rw [h]; exact ih

lemma atBoundary (j : ℕ) (counts : List ℕ) (f : List (Tree counts)) (q : ℕ) :
    boundary f q ≤ (bits counts f).length ∧
    finish (cap j counts) ((bits counts f).take (boundary f q)) = cap j counts := by
  have eq : bits counts f = bits counts (f.take q) ++ bits counts (f.drop q) := by
    simp only [bits,←List.flatMap_append,List.take_append_drop]
  unfold boundary
  rw [eq,List.take_append_length,List.length_append]
  exact ⟨by omega,whole _ _ _⟩

lemma next (j : ℕ) (counts : List ℕ) (f : List (Tree counts)) (q : ℕ) (hq : q<f.length) :
    boundary f q+1 < boundary f (q+1) ∧
    finish (cap j counts) ((bits counts f).take (boundary f q+1)) = j+counts.length := by
  have eq : bits counts f = bits counts (f.take q) ++ bits counts (f.drop q) := by
    simp only [bits,←List.flatMap_append,List.take_append_drop]
  rw [List.drop_eq_getElem_cons hq] at eq
  have step : boundary f (q+1) = boundary f q + (code counts f[q]).length := by
    unfold boundary
    rw [List.take_succ_eq_append_getElem hq]
    simp only [bits,List.flatMap_append,List.flatMap_singleton,List.length_append]
  have length_pos (x : Tree counts) : 0 < (body counts x).length := by
    cases counts <;> simp [body]
  constructor
  · rw [step]; have h := length_pos f[q]; simp only [code,List.length_cons]; omega
  · unfold boundary
    rw [eq,List.take_append]
    simp only [List.take_of_length_le (Nat.le_succ _),Nat.add_sub_cancel_left,bits,List.flatMap_cons,code,List.cons_append,List.take_succ_cons,List.take_zero]
    rw [finish_append]
    have w := whole j counts (f.take q)
    change finish (finish (cap j counts) (bits counts (f.take q))) [true] = _
    rw [w]; rfl

lemma increasing (t : ℕ → ℕ) {n : ℕ} (h : ∀ i<n, t i<t (i+1)) {i k : ℕ} (lt : i<k) (hi : k≤n) : t i<t k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases (Nat.le_of_lt_succ lt).lt_or_eq with prev | rfl
    · exact (ih prev (by omega)).trans (h _ (by omega))
    · exact h _ (by omega)

end
end OuterPassages

namespace BranchLaw
open MeasureTheory Filter Set PlanarExcursion RadialMarks RadialCounts TraceComparison
open FactorialLadder LadderRoutes ForestWalk ReflectedLevels RadialForests ForestMass ManyExcursions
open scoped Topology
noncomputable section

def outward (j i : ℕ) : ℝ :=
  let k := j+i+1
  Real.log ((k:ℝ)+1)/(Real.log ((k:ℝ)+1)+Real.log ((k:ℝ)+2))

lemma outward_eq {B : ℝ} (hB : 4 ≤ B) (j i : ℕ) : weight hB (j+i) false = outward j i :=
  FactorialLadder.outward hB (by omega)

lemma inward_eq {B : ℝ} (hB : 4 ≤ B) (j i : ℕ) : weight hB (j+i) true = 1-outward j i := by
  rw [←outward_eq hB]
  rfl

def law (j : ℕ) : List ℕ → ℕ → ℝ
  | [],m => outward j 0 ^ m
  | k::tail,m => BranchEntropy.mass m k (outward j (k::tail).length) * law j tail k

private lemma evaluate {B : ℝ} (hB : 4 ≤ B) (j top : ℕ) (counts : List ℕ) (m : ℕ)
    (ht : j+counts.length < top) :
    (RadialForests.multiplicity counts m:ℝ) *
      predicted (fun i => idealW hB top (j+i) false) (fun i => idealW hB top (j+i) true) counts m =
      law j counts m := by
  induction counts generalizing m with
  | nil =>
    have e : j+0 ≠ top := by simpa using ne_of_lt ht
    simp only [RadialForests.multiplicity,predicted,law,Nat.cast_one,one_mul,idealW,if_neg e,outward_eq hB]
  | cons k tail ih =>
    have e := ne_of_lt ht
    have fin := ih k (by simp at ht; omega)
    simp only [RadialForests.multiplicity,predicted,law,Nat.cast_mul,BranchEntropy.mass]
    rw [show idealW hB top (j+(k::tail).length) false = outward j (k::tail).length by rw [idealW,if_neg e,outward_eq hB],
      show idealW hB top (j+(k::tail).length) true = 1-outward j (k::tail).length by rw [idealW,if_neg e,inward_eq hB],←fin]
    ring

theorem probability_eq {B : ℝ} (hB : 4 ≤ B) (j : ℕ) (counts : List ℕ) (m : ℕ) :
    probability hB j counts m = law j counts m := evaluate hB j _ counts m (by unfold cap; omega)

theorem bounds {B : ℝ} (hB : 4 ≤ B) (j : ℕ) (counts : List ℕ) (m : ℕ)
    (z : Site) (hz : shell (start B (cap j counts)) z) :
    let δ := ((2*(m+counts.sum):ℕ):ℝ)*err B
    (1-δ)*law j counts m ≤ μ.real (ManyExcursions.event hB j counts m z) ∧
      μ.real (ManyExcursions.event hB j counts m z) ≤ Real.exp δ*law j counts m := by
  simpa only [probability_eq] using ManyExcursions.profile_bounds hB j counts m z hz

end
end BranchLaw

namespace FactorialBias
open Real Filter BranchLaw
open scoped Topology
noncomputable section

theorem bound {x : ℝ} (hx : 1 < x) :
    0 ≤ 1/2-log x/(log x+log (x+1)) ∧
      1/2-log x/(log x+log (x+1)) ≤ 1/(2*x*log x) := by
  have pos : 0 < x := by linarith
  have lp := Real.log_pos hx
  have inc := Real.log_lt_log pos (show x<x+1 by linarith)
  have den : 0 < log x+log (x+1) := by linarith
  have small := Real.log_le_sub_one_of_pos (div_pos (show 0<x+1 by linarith) pos)
  rw [log_div (by linarith) pos.ne'] at small
  have sm : (x+1)/x-1=1/x := by field_simp; ring
  rw [sm] at small
  have repr : (1/2:ℝ)-log x/(log x+log (x+1)) = (log (x+1)-log x)/(2*(log x+log (x+1))) := by field_simp; ring
  rw [repr]
  constructor
  · exact div_nonneg (by linarith) (by positivity)
  · calc
      _ ≤ (1/x)/(2*(log x+log (x+1))) := div_le_div_of_nonneg_right small (by positivity)
      _ ≤ (1/x)/(2*log x) := by apply div_le_div_of_nonneg_left (by positivity) (by positivity); linarith
      _ = _ := by ring

theorem outward_bias (j : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)*(outward j n - 1/2)) atTop (𝓝 0) := by
  let x := fun n : ℕ => (j:ℝ)+n+2
  have xp n : 1<x n := by dsimp [x]; linarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) j]
  have xx n : outward j n = log (x n)/(log (x n)+log (x n+1)) := by
    unfold outward; dsimp [x]; push_cast; ring_nf
  have xt : Tendsto x atTop atTop := tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) (fun n => by dsimp [x]; linarith [Nat.cast_nonneg (α:=ℝ) j]) tendsto_natCast_atTop_atTop
  have invlog := tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp xt)
  have lim : Tendsto (fun n : ℕ => (n:ℝ)*(1/2-outward j n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _ => (0:ℝ)) (h:=fun n => (log (x n))⁻¹) tendsto_const_nhds invlog
    · intro n; change 0 ≤ (n:ℝ)*(1/2-outward j n); rw [xx]; exact mul_nonneg (by positivity) (bound (xp n)).1
    · intro n; change (n:ℝ)*(1/2-outward j n) ≤ (log (x n))⁻¹; rw [xx]
      apply (mul_le_mul_of_nonneg_left (bound (xp n)).2 (by positivity : 0≤(n:ℝ))).trans
      have xpos : 0<x n := by linarith [xp n]
      have logpos := Real.log_pos (xp n)
      rw [←one_div]
      field_simp
      dsimp [x]; nlinarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) n]
  convert lim.neg using 2 <;> ring

end
end FactorialBias

namespace BranchScaling
open Real Set Filter BranchEntropy BranchDeviation
open scoped Topology
noncomputable section

def L (n : ℕ) := Real.log (n:ℝ)
def scale (n : ℕ) := (n:ℝ)^2*L n
def deltaScale (n : ℕ) := (n:ℝ)*L n

lemma log_top : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem exponent {ζ : ℝ} (hp : 0 < ζ) (m k : ℕ → ℕ) (j : ℕ)
    (hm : Tendsto m atTop atTop) (hk : Tendsto k atTop atTop)
    (mag : Tendsto (fun n => size (m n) (k n)/scale n) atTop (𝓝 (2*ζ)))
    (dif : Tendsto (fun n => ((m n:ℝ)-k n)/deltaScale n) atTop (𝓝 (2*ζ))) :
    Tendsto (fun n => log (mass (m n) (k n) (BranchLaw.outward j n))/L n) atTop (𝓝 (-(1+ζ))) := by
  let x := fun n => share (m n) (k n)
  let u := BranchLaw.outward j
  have pi : 0 < 2*ζ := by positivity
  have ninv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have linv := tendsto_inv_atTop_zero.comp log_top
  have good : ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ) ∧ 0 < L n ∧ 0 < size (m n) (k n) := by
    filter_upwards [eventually_ge_atTop 2,hm.eventually (eventually_ge_atTop 1)] with n hn mp
    have h : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
    refine ⟨by linarith,log_pos h,?_⟩
    unfold size; positivity [show 0 < m n by omega]
  have centered : Tendsto (fun n : ℕ => (n:ℝ)*(x n-1/2)) atTop (𝓝 (1/2:ℝ)) := by
    have raw := (dif.div mag pi.ne').div_const 2
    apply Tendsto.congr' _ (by simpa [pi.ne'] using raw)
    filter_upwards [good] with n h
    dsimp [x,share,deltaScale,scale]
    field_simp [h.1.ne',h.2.1.ne',h.2.2.ne']
    unfold size; ring
  have unc (f : ℕ → ℝ) (c : ℝ) (hd : Tendsto (fun n : ℕ => (n:ℝ)*(f n-1/2)) atTop (𝓝 c)) :
      Tendsto f atTop (𝓝 (1/2:ℝ)) := by
    have raw := (hd.mul ninv).add (tendsto_const_nhds (x:=(1/2:ℝ)))
    apply Tendsto.congr' _ (by simpa using raw)
    filter_upwards [good] with n h
    field_simp [h.1.ne'] <;> ring
  have bias := FactorialBias.outward_bias j
  have cen : Tendsto (fun n : ℕ => (n:ℝ)*(x n-u n)) atTop (𝓝 (1/2:ℝ)) := by
    have a := centered.sub bias
    rw [sub_zero] at a
    apply a.congr'
    filter_upwards with n
    dsimp [u]; ring
  have tilt : Tendsto (fun n => size (m n) (k n)*(x n-u n)^2/L n) atTop (𝓝 (ζ/2)) := by
    have raw := mag.mul (cen.pow 2)
    apply Tendsto.congr' _ (by convert raw using 2 <;> ring)
    filter_upwards [good] with n h
    change (size (m n) (k n)/scale n)*((n:ℝ)*(x n-u n))^2=_
    dsimp [scale]; field_simp [h.1.ne',h.2.1.ne'] <;> ring
  have logsize : Tendsto (fun n => log (size (m n) (k n))/L n) atTop (𝓝 2) := by
    have c := ((Real.continuousAt_log pi.ne').tendsto.comp mag).mul linv
    have l := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_top
    have raw := (c.add (tendsto_const_nhds (x:=(2:ℝ)))).add l
    apply Tendsto.congr' _ (by simpa using raw)
    filter_upwards [good] with n h
    change log (size (m n) (k n)/scale n)*(L n)⁻¹+2+log (L n)/L n=_
    rw [log_div h.2.2.ne' (by unfold scale; positivity [h.1,h.2.1]),scale,log_mul (by positivity [h.1]) h.2.1.ne',log_pow]
    dsimp [L] at *; field_simp [h.2.1.ne']; ring
  have result := BranchDeviation.exponent m k u hm hk (unc x _ centered) (unc u _ bias) logsize tilt
  convert result using 2 <;> first | rfl | ring

end
end BranchScaling

namespace CurveWindow
open Real Filter BranchEntropy BranchDeviation BranchScaling
open scoped Topology
noncomputable section

private lemma good : ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ) ∧ 0 < L n := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  exact ⟨by linarith,log_pos h⟩

private lemma relative : Tendsto (fun n : ℕ => ((n:ℝ)+1)/n) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply Tendsto.congr' _ (by simpa using h)
  filter_upwards [good] with n h
  change 1+(n:ℝ)⁻¹=((n:ℝ)+1)/n
  field_simp [h.1.ne'] <;> ring

theorem increment : Tendsto (fun n => (scale (n+1)-scale n)/deltaScale n) atTop (𝓝 2) := by
  let rem := fun n : ℕ => ((n:ℝ)+1)^2*(L (n+1)-L n)/deltaScale n
  have small : Tendsto rem atTop (𝓝 0) := by
    have upper := (relative.pow 2).mul (tendsto_inv_atTop_zero.comp log_top)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => (0:ℝ)) tendsto_const_nhds (by simpa using upper)
    · filter_upwards [good] with n h
      have loginc : L n ≤ L (n+1) := log_le_log h.1 (by push_cast; linarith)
      exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr loginc)) (mul_pos h.1 h.2).le
    · filter_upwards [good] with n h
      have lp := log_le_sub_one_of_pos (div_pos (show 0 < (n:ℝ)+1 by linarith [h.1]) h.1)
      rw [log_div (by linarith [h.1]) h.1.ne'] at lp
      have sm : ((n:ℝ)+1)/n-1=1/n := by field_simp [h.1.ne'] <;> ring
      rw [sm] at lp
      have st : L (n+1)-L n ≤ 1/n := by simpa [L] using lp
      change rem n ≤ (((n:ℝ)+1)/n)^2*(L n)⁻¹
      calc
        rem n ≤ ((n:ℝ)+1)^2*(1/n)/deltaScale n :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left st (sq_nonneg _)) (mul_pos h.1 h.2).le
        _ = _ := by unfold deltaScale; ring
  have lower := (tendsto_const_nhds (x:=(2:ℝ))).add (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply Tendsto.congr' _ (by simpa using lower.add small)
  filter_upwards [good] with n h
  change (2+(n:ℝ)⁻¹)+rem n=(scale (n+1)-scale n)/deltaScale n
  dsimp only [rem,scale,deltaScale]; push_cast
  field_simp [h.1.ne',h.2.ne']; ring

private lemma noise (a : ℕ → ℝ) (bound : ∀ᶠ n : ℕ in atTop, |a n| ≤ (n:ℝ)+1) :
    Tendsto (fun n => a n/deltaScale n) atTop (𝓝 0) := by
  have upper := relative.mul (tendsto_inv_atTop_zero.comp log_top)
  have lim : Tendsto (fun n : ℕ => ((n:ℝ)+1)/deltaScale n) atTop (𝓝 0) := by
    simpa only [deltaScale,div_eq_mul_inv,mul_inv_rev,mul_comm,mul_left_comm,mul_assoc,one_mul,mul_zero,zero_mul,Function.comp_apply] using upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using lim.neg) lim
  · filter_upwards [good,bound] with n h b
    change -(((n:ℝ)+1)/deltaScale n) ≤ _
    rw [←neg_div]; exact div_le_div_of_nonneg_right (abs_le.mp b).1 (mul_pos h.1 h.2).le
  · filter_upwards [good,bound] with n h b
    exact div_le_div_of_nonneg_right (abs_le.mp b).2 (mul_pos h.1 h.2).le

/-- All choices of integer counts in adjacent successful windows have the
same one-step exponent. Counts at the higher level are the parents. -/
theorem exponent {ζ : ℝ} (hp : 0 < ζ) (m k : ℕ → ℕ) (j : ℕ)
    (parents : ∀ᶠ n : ℕ in atTop, |(m n:ℝ)-ζ*scale (n+1)| ≤ (n:ℝ)+1)
    (children : ∀ᶠ n : ℕ in atTop, |(k n:ℝ)-ζ*scale n| ≤ (n:ℝ)) :
    Tendsto (fun n => log (mass (m n) (k n) (BranchLaw.outward j n))/L n) atTop (𝓝 (-(1+ζ))) := by
  have en := noise _ parents
  have ek := noise (fun n => (k n:ℝ)-ζ*scale n) (children.mono (fun n h => by linarith))
  have dif : Tendsto (fun n => ((m n:ℝ)-k n)/deltaScale n) atTop (𝓝 (2*ζ)) := by
    have h := (en.add ((tendsto_const_nhds (x:=ζ)).mul increment)).sub ek
    convert h using 2 <;> ring
  have inv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have kscaled : Tendsto (fun n => (k n:ℝ)/scale n) atTop (𝓝 ζ) := by
    have h := (tendsto_const_nhds (x:=ζ)).add (ek.mul inv)
    apply Tendsto.congr' _ (by simpa using h)
    filter_upwards [good] with n p
    change ζ + (((k n:ℝ)-ζ*scale n)/deltaScale n)*(n:ℝ)⁻¹=_
    unfold scale deltaScale; field_simp [p.1.ne',p.2.ne']; ring
  have mscaled : Tendsto (fun n => (m n:ℝ)/scale n) atTop (𝓝 ζ) := by
    have h := kscaled.add (dif.mul inv)
    apply Tendsto.congr' _ (by simpa using h)
    filter_upwards [good] with n p
    change (k n:ℝ)/scale n + (((m n:ℝ)-k n)/deltaScale n)*(n:ℝ)⁻¹=_
    unfold scale deltaScale; field_simp [p.1.ne',p.2.ne']; ring
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  have sc : Tendsto scale atTop atTop := by
    change Tendsto (fun n : ℕ => (n:ℝ)^2*L n) atTop atTop
    simpa only [pow_two] using (t.atTop_mul_atTop₀ t).atTop_mul_atTop₀ log_top
  have top (a : ℕ → ℕ) (asym : Tendsto (fun n => (a n:ℝ)/scale n) atTop (𝓝 ζ)) : Tendsto a atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
    apply Tendsto.congr' _ (sc.atTop_mul_pos hp asym)
    filter_upwards [good] with n p
    change scale n*((a n:ℝ)/scale n)=_
    field_simp [show scale n≠0 by unfold scale; positivity [p.1,p.2]]
  apply BranchScaling.exponent hp m k j (top m mscaled) (top k kscaled) _ dif
  have both := mscaled.add kscaled
  rw [show ζ+ζ=2*ζ by ring] at both
  apply both.congr'
  filter_upwards with n
  change (m n:ℝ)/scale n+(k n:ℝ)/scale n=((m n:ℝ)+k n)/scale n
  ring

end
end CurveWindow

namespace WindowLaw
open Real Set Filter BranchEntropy BranchScaling
open scoped Topology
noncomputable section

def center (ζ : ℝ) (n : ℕ) := ζ*scale n
def near (ζ : ℝ) (n a : ℕ) := |(a:ℝ)-center ζ n| ≤ n
def mid (ζ : ℝ) (n : ℕ) := ⌊center ζ n⌋₊

lemma center_nonneg {ζ : ℝ} (hp : 0 < ζ) {n : ℕ} (hn : 1≤n) : 0≤center ζ n := by
  have h := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ)≤n)
  unfold center scale L; positivity

lemma round_near {ζ : ℝ} (hp : 0 < ζ) {n : ℕ} (hn : 1≤n) : near ζ n (mid ζ n) := by
  have lo := Nat.floor_le (center_nonneg hp hn)
  have hi := Nat.lt_floor_add_one (center ζ n)
  have nr : (1:ℝ)≤n := by exact_mod_cast hn
  unfold near mid; apply abs_le.mpr; constructor <;> linarith

def localLog (j n a b : ℕ) := log (mass a b (BranchLaw.outward j n))/L n

/-- Uniformity over all integer choices in both windows, including choices
varying adversarially with the level. -/
theorem uniform {ζ ε : ℝ} (hp : 0 < ζ) (he : 0 < ε) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ a b, near ζ (n+1) a → near ζ n b →
      |localLog j n a b - (-(1+ζ))| < ε := by
  classical
  let bad (n : ℕ) (v : ℕ × ℕ) := near ζ (n+1) v.1 ∧ near ζ n v.2 ∧
    ¬ |localLog j n v.1 v.2 - (-(1+ζ))| < ε
  let chosen (n : ℕ) := if h : ∃ v, bad n v then Classical.choose h else (mid ζ (n+1),mid ζ n)
  have fails n (h : ∃ v, bad n v) : bad n (chosen n) := by simpa only [chosen,dif_pos h] using Classical.choose_spec h
  have valid : ∀ᶠ n : ℕ in atTop, near ζ (n+1) (chosen n).1 ∧ near ζ n (chosen n).2 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    by_cases h : ∃ v, bad n v
    · exact ⟨(fails n h).1,(fails n h).2.1⟩
    · simpa only [chosen,dif_neg h] using And.intro (round_near hp (by omega : 1≤n+1)) (round_near hp hn)
  have limit := CurveWindow.exponent hp (fun n => (chosen n).1) (fun n => (chosen n).2) j
    (valid.mono (fun _ h => by simpa [near,center] using h.1)) (valid.mono (fun _ h => h.2))
  filter_upwards [limit.eventually (Metric.ball_mem_nhds _ he)] with n inside a b ha hb
  by_contra no
  have fail := fails n ⟨(a,b),ha,hb,no⟩
  exact fail.2.2 (by simpa [localLog,Real.dist_eq] using inside)

def band (ζ : ℝ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc (mid ζ n-n) (mid ζ n+n)).filter (near ζ n)

lemma card_bounds {ζ : ℝ} (hp : 0 < ζ) {n : ℕ} (hn : 1≤n) :
    n+1 ≤ (band ζ n).card ∧ (band ζ n).card ≤ 2*n+1 := by
  classical
  have fm := Nat.floor_le (center_nonneg hp hn)
  have fn := Nat.lt_floor_add_one (center ζ n)
  have nr : (1:ℝ)≤n := by exact_mod_cast hn
  have inc : Finset.Icc (mid ζ n) (mid ζ n+n) ⊆ band ζ n := by
    intro x hx
    obtain ⟨l,h⟩ := Finset.mem_Icc.mp hx
    unfold band
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,h⟩,?_⟩
    have a : (mid ζ n:ℝ) ≤ x := by exact_mod_cast l
    have b : (x:ℝ) ≤ (mid ζ n:ℝ)+n := by exact_mod_cast h
    change |(x:ℝ)-center ζ n| ≤ n
    unfold mid at a b; exact abs_le.mpr ⟨by linarith,by linarith⟩
  have lower := Finset.card_le_card inc
  have upper := Finset.card_filter_le (Finset.Icc (mid ζ n-n) (mid ζ n+n)) (near ζ n)
  rw [Nat.card_Icc] at lower upper
  exact ⟨by omega,by unfold band; omega⟩

end
end WindowLaw

namespace WindowSum
open Real Set Filter BranchEntropy BranchScaling BranchLaw WindowLaw
open scoped Topology
noncomputable section

def weight (ζ : ℝ) (j n a : ℕ) := ∑ b ∈ band ζ n, mass a b (outward j n)

lemma bias_range (j n : ℕ) : 0 < outward j n ∧ outward j n < 1 := by
  let i := j+n+1
  have a : 1 < (i:ℝ)+1 := by dsimp [i]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) j]
  have b : 1 < (i:ℝ)+2 := by linarith
  have l := Real.log_pos a
  have u := Real.log_pos b
  exact ⟨div_pos l (add_pos l u),(div_lt_one (add_pos l u)).mpr (by linarith)⟩

lemma positive {j n a b : ℕ} (ha : 0 < a) : 0 < mass a b (outward j n) := by
  have p := bias_range j n
  have c := Nat.choose_pos (show b≤a+b-1 by omega)
  unfold mass; positivity [p.1,sub_pos.mpr p.2]

lemma parent_pos {ζ : ℝ} (hp : 0 < ζ) :
    ∀ᶠ n : ℕ in atTop, ∀ a, near ζ n a → 0 < a := by
  have big := ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_atTop₀ log_top).const_mul_atTop hp
  filter_upwards [big.eventually (eventually_gt_atTop 1),eventually_ge_atTop 2] with n hn hn' a ha
  change 1 < ζ*((n:ℝ)*L n) at hn
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have large : (n:ℝ) < WindowLaw.center ζ n := by unfold WindowLaw.center scale; nlinarith [mul_lt_mul_of_pos_right hn p]
  have h := (abs_le.mp ha).1
  by_contra! bad; have zero : a=0 := by omega
  rw [zero,Nat.cast_zero] at h; linarith

theorem bounds {ζ η : ℝ} (hp : 0 < ζ) (he : 0 < η) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ a, near ζ (n+1) a →
      exp ((-ζ-η)*L n) ≤ weight ζ j n a ∧ weight ζ j n a ≤ 3*exp ((-ζ+η)*L n) := by
  classical
  have pos := (tendsto_add_atTop_nat 1).eventually (parent_pos hp)
  filter_upwards [uniform hp he j,pos,eventually_ge_atTop 2] with n un p hn a ha
  have nr : (1:ℝ)<n := by exact_mod_cast (show 1 < n by omega)
  have lpos : 0 < L n := log_pos nr
  have term (b) (hb : b ∈ band ζ n) :
      exp ((-(1+ζ)-η)*L n) ≤ mass a b (outward j n) ∧ mass a b (outward j n) ≤ exp ((-(1+ζ)+η)*L n) := by
    have h := abs_lt.mp (un a b ha (Finset.mem_filter.mp hb).2)
    have mp := positive (j:=j) (n:=n) (b:=b) (p a ha)
    change -η < log (mass a b (outward j n))/L n- (-(1+ζ)) ∧ log (mass a b (outward j n))/L n- (-(1+ζ)) < η at h
    exact ⟨(Real.le_log_iff_exp_le mp).mp ((le_div_iff₀ lpos).mp (by linarith [h.1])),
      (Real.log_le_iff_le_exp mp).mp ((div_le_iff₀ lpos).mp (by linarith [h.2]))⟩
  obtain ⟨cardLo,cardHi⟩ := card_bounds hp (show 1≤n by omega)
  have lo := Finset.sum_le_sum (s:=band ζ n) fun b hb => (term b hb).1
  have hi := Finset.sum_le_sum (s:=band ζ n) fun b hb => (term b hb).2
  simp only [Finset.sum_const,nsmul_eq_mul] at lo hi
  have cLo : (n:ℝ) ≤ (band ζ n).card := by exact_mod_cast (show n≤(band ζ n).card by omega)
  have cHi : ((band ζ n).card:ℝ) ≤ 3*n := by exact_mod_cast (show (band ζ n).card ≤ 3*n by omega)
  have en : exp (L n) = (n:ℝ) := exp_log (by linarith)
  constructor
  · apply le_trans _ lo
    calc
      _ = exp (L n)*exp ((-(1+ζ)-η)*L n) := by rw [←exp_add]; congr 1; ring
      _ ≤ _ := en ▸ mul_le_mul_of_nonneg_right cLo (exp_pos _).le
  · apply hi.trans
    calc
      _ ≤ (3*(n:ℝ))*exp ((-(1+ζ)+η)*L n) := mul_le_mul_of_nonneg_right cHi (exp_pos _).le
      _ = _ := by rw [←en,mul_assoc,←exp_add]; congr 2; ring

theorem uniform_log {ζ ε : ℝ} (hp : 0 < ζ) (he : 0 < ε) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ a, near ζ (n+1) a → |log (weight ζ j n a)/L n + ζ| < ε := by
  have const := (tendsto_const_nhds (x:=log 3)).mul (tendsto_inv_atTop_zero.comp log_top)
  have tiny : ∀ᶠ n : ℕ in atTop, log 3/L n < ε/2 := by
    simpa [div_eq_mul_inv] using const.eventually_lt_const (by linarith : log 3*0 < ε/2)
  filter_upwards [bounds hp (show 0 < ε/2 by linarith) j,tiny,eventually_ge_atTop 2] with n b t hn a ha
  have ⟨lo,hi⟩ := b a ha
  have w := (exp_pos _).trans_le lo
  have lower := (Real.le_log_iff_exp_le w).mpr lo
  have upper := Real.log_le_log w hi
  rw [Real.log_mul (by norm_num : (3:ℝ)≠0) (exp_pos _).ne',Real.log_exp] at upper
  have lp : 0 < L n := log_pos (by exact_mod_cast (show 1 < n by omega))
  apply abs_lt.mpr
  constructor
  · have h := (le_div_iff₀ lp).mpr lower; linarith
  · have h := (div_lt_iff₀ lp).mp t
    have bnd : log (weight ζ j n a)/L n < ε-ζ := (div_lt_iff₀ lp).mpr (by nlinarith)
    linarith

end
end WindowSum

namespace WindowProfiles
open MeasureTheory Set Filter PlanarExcursion RadialMarks FactorialLadder LadderRoutes
open BranchEntropy BranchLaw BranchScaling WindowLaw ManyExcursions ReflectedLevels
open scoped Topology
noncomputable section

def success (ζ : ℝ) (j : ℕ) : ℕ → ℕ → ℝ
  | 0,a => outward j 0 ^ a
  | n+1,a => ∑ b ∈ band ζ (n+1), mass a b (outward j (n+1))*success ζ j n b

def families (ζ : ℝ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n+1 => ((band ζ (n+1)) ×ˢ (families ζ n)).image (fun p => p.1 :: p.2)

def budget (ζ : ℝ) : ℕ → ℕ
  | 0 => 0
  | n+1 => mid ζ (n+1)+(n+1)+budget ζ n

theorem shape {ζ : ℝ} {n : ℕ} {cs : List ℕ} (hc : cs ∈ families ζ n) :
    cs.length=n ∧ cs.sum≤budget ζ n := by
  classical
  induction n generalizing cs with
  | zero => have e : cs=[] := Finset.mem_singleton.mp hc; subst cs; exact ⟨rfl,le_rfl⟩
  | succ n ih =>
    obtain ⟨⟨b,tail⟩,h,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hb,ht⟩ := Finset.mem_product.mp h
    have up := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
    obtain ⟨height,size⟩ := ih ht
    exact ⟨congrArg Nat.succ height,Nat.add_le_add up size⟩

theorem sum_law (ζ : ℝ) (j n a : ℕ) : (∑ cs ∈ families ζ n, law j cs a)=success ζ j n a := by
  induction n generalizing a with
  | zero => simp [families,law,success]
  | succ n ih =>
    change ∑ cs ∈ ((band ζ (n+1)) ×ˢ (families ζ n)).image (fun p => p.1 :: p.2), law j cs a = _
    rw [Finset.sum_image (by rintro ⟨b,cs⟩ _ ⟨b',cs'⟩ _ eq; exact Prod.ext (List.cons.inj eq).1 (List.cons.inj eq).2),
      Finset.sum_product]
    unfold success
    apply Finset.sum_congr rfl; intro b hb
    rw [←ih b,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro tail ht
    simp only [law,List.length_cons,(shape ht).1]

def event {B : ℝ} (hB : 4 ≤ B) (ζ : ℝ) (j n a : ℕ) (z : Site) : Set Path :=
  ⋃ cs ∈ families ζ n, ManyExcursions.event hB j cs a z

private lemma measurable_profile {B : ℝ} (hB : 4≤B) (j a : ℕ) (cs : List ℕ) (z : Site) :
    MeasurableSet (ManyExcursions.event hB j cs a z) := MeasurableSet.biUnion ((ForestConcatenation.words cs a).countable_toSet)
      (fun bs _ => ReflectedWords.measurable_event _ _ _ bs _)

lemma law_nonneg (j : ℕ) (cs : List ℕ) (a : ℕ) : 0 ≤ law j cs a := by
  have one (i) : 0≤outward j i ∧ outward j i≤1 := by
    let k := j+i+1
    have v : 1 < (k:ℝ)+1 := by dsimp [k]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) i]
    have h := Real.log_pos v
    have g := Real.log_pos (by linarith : 1 < (k:ℝ)+2)
    exact ⟨div_nonneg h.le (add_pos h g).le,(div_le_one (add_pos h g)).mpr (by linarith)⟩
  induction cs generalizing a with
  | nil => exact pow_nonneg (one 0).1 a
  | cons b cs ih =>
    unfold law mass
    positivity [(one (b::cs).length).1,sub_nonneg.mpr (one (b::cs).length).2,ih b]

theorem bounds {B : ℝ} (hB : 4≤B) (ζ : ℝ) (j n a : ℕ) (z : Site) (hz : shell (start B (j+n+1)) z) :
    let δ := ((2*(a+budget ζ n):ℕ):ℝ)*err B
    (1-δ)*success ζ j n a ≤ μ.real (event hB ζ j n a z) ∧
      μ.real (event hB ζ j n a z) ≤ Real.exp δ*success ζ j n a := by
  let A := families ζ n
  let δ := ((2*(a+budget ζ n):ℕ):ℝ)*err B
  have dis : (↑A : Set (List ℕ)).PairwiseDisjoint (fun cs => ManyExcursions.event hB j cs a z) :=
    fun cs hc ds hd ne => ForestPrefixes.disjoint_profiles hB j a ((shape hc).1.trans (shape hd).1.symm) ne z
  dsimp only
  rw [show μ.real (event hB ζ j n a z) = ∑ cs ∈ A, μ.real (ManyExcursions.event hB j cs a z) from
    measureReal_biUnion_finset dis (fun cs _ => measurable_profile _ _ _ _ _),←sum_law ζ j n a,Finset.mul_sum,Finset.mul_sum]
  have term (cs) (hc : cs ∈ A) :
      (1-δ)*law j cs a ≤ μ.real (ManyExcursions.event hB j cs a z) ∧
      μ.real (ManyExcursions.event hB j cs a z) ≤ Real.exp δ*law j cs a := by
    have b := BranchLaw.bounds hB j cs a z (by simpa only [cap,(shape hc).1] using hz)
    have len : ((2*(a+cs.sum):ℕ):ℝ) ≤ ((2*(a+budget ζ n):ℕ):ℝ) := by exact_mod_cast (show 2*(a+cs.sum)≤2*(a+budget ζ n) by linarith [(shape hc).2])
    have d := mul_le_mul_of_nonneg_right len (err_nonneg hB)
    exact ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left d 1) (law_nonneg j cs a)).trans b.1,
      b.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr d) (law_nonneg j cs a))⟩
  exact ⟨Finset.sum_le_sum (fun cs h => (term cs h).1),Finset.sum_le_sum (fun cs h => (term cs h).2)⟩

end
end WindowProfiles

namespace SuccessfulChain
open Real Filter Set WindowProfiles BranchEntropy BranchLaw BranchScaling WindowLaw WindowSum
open scoped Topology
noncomputable section

def F (n : ℕ) := log (n.factorial:ℝ)
lemma F_top : Tendsto F atTop atTop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop)
lemma F_succ (n : ℕ) : F (n+1)=F n+L (n+1) := by
  unfold F L; rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_comm]

lemma mem_band {ζ : ℝ} (hp : 0 < ζ) {n a : ℕ} (hn : 1 ≤ n) : a ∈ band ζ n ↔ near ζ n a := by
  classical
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  intro h
  have f := Nat.floor_le (center_nonneg hp hn)
  have g := Nat.lt_floor_add_one (WindowLaw.center ζ n)
  have b := abs_le.mp h
  have left : (mid ζ n:ℝ) ≤ a+n := by unfold mid; linarith [b.1]
  have right : (a:ℝ) < (mid ζ n:ℝ)+n+1 := by unfold mid; linarith [b.2]
  have le : mid ζ n ≤ a+n := by exact_mod_cast left
  have lt : a < mid ζ n+n+1 := by exact_mod_cast right
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h⟩

private lemma mass_nonneg (j n a b : ℕ) : 0 ≤ mass a b (outward j n) := by
  have r := bias_range j n
  unfold mass; positivity [r.1,sub_nonneg.mpr r.2.le]

lemma nonneg (ζ : ℝ) (j n a : ℕ) : 0 ≤ success ζ j n a := by
  induction n generalizing a with
  | zero => exact pow_nonneg (bias_range j 0).1.le a
  | succ n ih => exact Finset.sum_nonneg fun b _ => mul_nonneg (mass_nonneg j (n+1) a b) (ih b)

lemma pos {ζ : ℝ} (hp : 0 < ζ) (j n a : ℕ) (ha : 0 < a) : 0 < success ζ j n a := by
  induction n generalizing a with
  | zero => exact pow_pos (bias_range j 0).1 a
  | succ n ih =>
    let b := mid ζ (n+1)+1
    have nb : near ζ (n+1) b := by
      have f := Nat.floor_le (center_nonneg hp (by omega : 1 ≤ n+1))
      have g := Nat.lt_floor_add_one (WindowLaw.center ζ (n+1))
      unfold near; dsimp [b,mid]; push_cast; apply abs_le.mpr
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) n]
    exact Finset.sum_pos' (fun c _ => mul_nonneg (mass_nonneg _ _ _ _) (nonneg ζ j n c))
      ⟨b,(mem_band hp (by omega)).mpr nb,mul_pos (positive ha) (ih b (by dsimp [b]; omega))⟩

private lemma local_step {ζ ε : ℝ} (hp : 0 < ζ) (he : 0 < ε) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ a, near ζ (n+1) a →
      exp ((-ζ-ε)*L n) ≤ weight ζ j n a ∧ weight ζ j n a ≤ exp ((-ζ+ε)*L n) := by
  filter_upwards [WindowSum.uniform_log hp he j,WindowSum.bounds hp (show (0:ℝ)<1 by norm_num) j,eventually_ge_atTop 2] with n logs bnd hn a ha
  have p := (exp_pos _).trans_le (bnd a ha).1
  have ⟨l,h⟩ := abs_lt.mp (logs a ha)
  have lp : 0 < L n := log_pos (by exact_mod_cast (show 1 < n by omega))
  exact ⟨(le_log_iff_exp_le p).mp ((le_div_iff₀ lp).mp (by linarith)),(log_le_iff_le_exp p).mp ((div_le_iff₀ lp).mp (by linarith))⟩

theorem exponential_bounds {ζ ε : ℝ} (hp : 0 < ζ) (he : 0 < ε) (j : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ a, near ζ (n+1) a →
      c*exp ((-ζ-ε)*F n) ≤ success ζ j n a ∧ success ζ j n a ≤ C*exp ((-ζ+ε)*F n) := by
  obtain ⟨K,step⟩ := eventually_atTop.mp ((local_step hp he j).and (parent_pos hp))
  let A := band ζ (K+1)
  have nonempty : A.Nonempty := ⟨mid ζ (K+1),(mem_band hp (by omega)).mpr (round_near hp (by omega))⟩
  obtain ⟨l,hl,minimum⟩ := A.exists_min_image (success ζ j K) nonempty
  obtain ⟨u,hu,maximum⟩ := A.exists_max_image (success ζ j K) nonempty
  have good (a) (ha : a∈A) := pos hp j K a ((step (K+1) (by omega)).2 a ((mem_band hp (by omega)).mp ha))
  let c := success ζ j K l / exp ((-ζ-ε)*F K)
  let C := success ζ j K u / exp ((-ζ+ε)*F K)
  refine ⟨c,C,div_pos (good l hl) (exp_pos _),div_pos (good u hu) (exp_pos _),eventually_atTop.mpr ⟨K,?_⟩⟩
  intro n hn
  induction n,hn using Nat.le_induction with
  | base =>
    intro a ha
    have m := (mem_band hp (by omega)).mpr ha
    simpa [c,C] using And.intro (minimum a m) (maximum a m)
  | succ n gn ih =>
    intro a ha
    have w := (step (n+1) (by omega)).1 a ha
    have lo := Finset.sum_le_sum (s:=band ζ (n+1)) fun b hb =>
      mul_le_mul_of_nonneg_left (ih b ((mem_band hp (by omega)).mp hb)).1 (mass_nonneg j (n+1) a b)
    have hi := Finset.sum_le_sum (s:=band ζ (n+1)) fun b hb =>
      mul_le_mul_of_nonneg_left (ih b ((mem_band hp (by omega)).mp hb)).2 (mass_nonneg j (n+1) a b)
    rw [←Finset.sum_mul] at lo hi
    change weight ζ j (n+1) a * (c*exp ((-ζ-ε)*F n)) ≤ success ζ j (n+1) a at lo
    change success ζ j (n+1) a ≤ weight ζ j (n+1) a * (C*exp ((-ζ+ε)*F n)) at hi
    have cpos : 0 < c := div_pos (good l hl) (exp_pos _)
    have Cpos : 0 < C := div_pos (good u hu) (exp_pos _)
    have l := (mul_le_mul_of_nonneg_right w.1 (mul_pos cpos (exp_pos _)).le).trans lo
    have h := hi.trans (mul_le_mul_of_nonneg_right w.2 (mul_pos Cpos (exp_pos _)).le)
    simpa only [F_succ,mul_add,exp_add,mul_left_comm,mul_assoc,mul_comm] using And.intro l h

theorem uniform_log {ζ ε : ℝ} (hp : 0 < ζ) (he : 0 < ε) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ a, near ζ (n+1) a → |log (success ζ j n a)/F n+ζ| < ε := by
  obtain ⟨c,C,cl,cu,b⟩ := exponential_bounds hp (show 0<ε/2 by linarith) j
  have tiny (v : ℝ) : ∀ᶠ n : ℕ in atTop, |v/F n| < ε/2 := by
    have t : Tendsto (fun n => v/F n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=v)).mul (tendsto_inv_atTop_zero.comp F_top)
    exact (t.eventually (Metric.ball_mem_nhds _ (show 0<ε/2 by linarith))).mono (fun n h => by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using h)
  filter_upwards [b,tiny (log c),tiny (log C),F_top.eventually (eventually_gt_atTop 0)] with n b csmall Csmall fp a ha
  obtain ⟨lo,hi⟩ := b a ha
  have low := log_le_log (mul_pos cl (exp_pos _)) lo
  have high := log_le_log ((mul_pos cl (exp_pos _)).trans_le lo) hi
  rw [log_mul cl.ne' (exp_pos _).ne',log_exp] at low
  rw [log_mul cu.ne' (exp_pos _).ne',log_exp] at high
  have lc := (lt_div_iff₀ fp).mp (abs_lt.mp csmall).1
  have uc := (div_lt_iff₀ fp).mp (abs_lt.mp Csmall).2
  have l : -ζ-ε < log (success ζ j n a)/F n := (lt_div_iff₀ fp).mpr (by nlinarith)
  have u : log (success ζ j n a)/F n < -ζ+ε := (div_lt_iff₀ fp).mpr (by nlinarith)
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem exponent {ζ : ℝ} (hp : 0 < ζ) (j : ℕ) (a : ℕ → ℕ)
    (ha : ∀ᶠ n : ℕ in atTop, near ζ (n+1) (a n)) :
    Tendsto (fun n => log (success ζ j n (a n))/F n) atTop (𝓝 (-ζ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [uniform_log hp he j,ha] with n h w
  simpa [Real.dist_eq] using h (a n) w

end
end SuccessfulChain

namespace SuccessfulWalk
open Real Filter Set MeasureTheory PlanarExcursion RadialMarks FactorialLadder LadderRoutes
open BranchLaw BranchScaling WindowLaw WindowProfiles ManyExcursions SuccessfulChain ReflectedLevels
open PointHitting (length)
open scoped Topology
noncomputable section

def base (n : ℕ) : ℝ := ((n:ℝ)+2)^5
lemma admissible (n : ℕ) : 4 ≤ base n := by
  unfold base
  have : (2:ℝ)^5 ≤ ((n:ℝ)+2)^5 := pow_le_pow_left₀ (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n]) _
  linarith

private lemma magnitude {ζ : ℝ} (hp : 0 < ζ) {n : ℕ} (hn : 1 ≤ n) :
    WindowLaw.center ζ n+(n:ℝ) ≤ (ζ+1)*(n:ℝ)^3 := by
  have r : (1:ℝ) ≤ n := by exact_mod_cast hn
  have logle := Real.log_le_sub_one_of_pos (show (0:ℝ)<n by linarith)
  have core : ζ*((n:ℝ)^2*L n) ≤ ζ*((n:ℝ)^2*(n:ℝ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by dsimp [L]; linarith) (sq_nonneg _)) hp.le
  have pow : (n:ℝ) ≤ (n:ℝ)^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr r) (sq_nonneg (n:ℝ)),sq_nonneg ((n:ℝ)-1)]
  unfold WindowLaw.center scale; nlinarith

private lemma budget_upper {ζ : ℝ} (hp : 0 < ζ) (n : ℕ) :
    (budget ζ n:ℝ) ≤ (n:ℝ)*(ζ+1)*((n:ℝ)+1)^3 := by
  induction n with
  | zero => simp [budget]
  | succ n ih =>
    have b : (mid ζ (n+1):ℝ)+(n+1:ℝ) ≤ (ζ+1)*(n+1:ℝ)^3 := by
      have f := Nat.floor_le (center_nonneg hp (by omega : 1 ≤ n+1))
      have g := magnitude hp (by omega : 1 ≤ n+1)
      push_cast at g; unfold mid; linarith
    have h : ((n:ℝ)+1)^3 ≤ ((n:ℝ)+1+1)^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
    have m := mul_le_mul_of_nonneg_left h (show 0 ≤ ((n:ℝ)+1)*(ζ+1) by positivity)
    simp only [budget,Nat.cast_add,Nat.cast_one]
    nlinarith

theorem small {ζ : ℝ} (hp : 0 < ζ) (a : ℕ → ℕ) (hw : ∀ᶠ n : ℕ in atTop, near ζ (n+1) (a n)) :
    Tendsto (fun n => ((2*(a n+budget ζ n):ℕ):ℝ)*err (base n)) atTop (𝓝 0) := by
  let K := 16*(ζ+1)/(3*log 2)
  have shift : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) (fun _ => by linarith) tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun n : ℕ => K/((n:ℝ)+2)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=K)).mul (tendsto_inv_atTop_zero.comp shift)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => (0:ℝ)) tendsto_const_nhds lim
  · exact Eventually.of_forall fun n => mul_nonneg (by positivity) (err_nonneg (admissible n))
  filter_upwards [hw] with n w
  have m := magnitude hp (by omega : 1 ≤ n+1)
  have t := (abs_le.mp w).2
  push_cast at m t
  have k := budget_upper hp n
  have bound : (a n:ℝ)+(budget ζ n:ℝ) ≤ (ζ+1)*((n:ℝ)+1)^4 := by nlinarith
  have p : 0 < (n:ℝ)+2 := by positivity
  have q := Real.log_pos (by norm_num : (1:ℝ)<2)
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith : (n:ℝ)+1 ≤ n+2) 4) (show 0 ≤ ζ+1 by linarith)
  change ((2*(a n+budget ζ n):ℕ):ℝ)*(8/(((n:ℝ)+2)^5*(3*log 2))) ≤ K/((n:ℝ)+2)
  dsimp [K]; push_cast; field_simp
  nlinarith only [bound.trans e]

theorem ratio {ζ : ℝ} (hp : 0 < ζ) (j : ℕ) (a : ℕ → ℕ) (hw : ∀ᶠ n : ℕ in atTop, near ζ (n+1) (a n))
    (z : ℕ → Site) (hz : ∀ n, shell (start (base n) (j+n+1)) (z n)) :
    Tendsto (fun n => μ.real (WindowProfiles.event (admissible n) ζ j n (a n) (z n))/success ζ j n (a n)) atTop (𝓝 1) := by
  have s := small hp a hw
  have lo := (tendsto_const_nhds (x:=(1:ℝ))).sub s
  have hi := Real.continuous_exp.continuousAt.tendsto.comp s
  rw [sub_zero] at lo; rw [exp_zero] at hi
  have positive : ∀ᶠ n : ℕ in atTop, 0 < success ζ j n (a n) := by
    have p := (tendsto_add_atTop_nat 1).eventually (WindowSum.parent_pos hp)
    filter_upwards [hw,p] with n h w; exact SuccessfulChain.pos hp _ _ _ (w _ h)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [positive] with n p; exact (le_div_iff₀ p).mpr (WindowProfiles.bounds (admissible n) _ _ _ _ _ (hz n)).1
  · filter_upwards [positive] with n p; exact (div_le_iff₀ p).mpr (WindowProfiles.bounds (admissible n) _ _ _ _ _ (hz n)).2

end
end SuccessfulWalk

namespace ShortReturn
open MeasureTheory Set PlanarExcursion RadialMarks LevelTrace TraceComparison AnnulusAccuracy
open FactorialLadder LadderRoutes ReflectedLevels ReflectedWords
open scoped ENNReal Topology
noncomputable section

structure Collar (B : ℝ) (cap : ℕ) where
  far : ℝ
  gap : start B cap+1 < far

def inner (B : ℝ) (cap : ℕ) := radius B (cap+1)

def shortHop {B : ℝ} (hB : 4 ≤ B) (cap : ℕ) (D : Collar B cap) : Hop where
  inner := inner B cap
  middle := start B cap
  outer := D.far
  inward := true
  positive := hB.trans (base_le (by linarith) _)
  innerGap := gap hB (k:=cap+1) (by omega)
  outerGap := D.gap

end
end ShortReturn

namespace RadiusCalibration
open Real Filter Set MeasureTheory PlanarExcursion RadialMarks FactorialLadder LadderRoutes
open BranchEntropy BranchScaling WindowLaw WindowProfiles SuccessfulChain SuccessfulWalk
open scoped Topology
noncomputable section

def outer (j n : ℕ) := start (base n) (j+n+1)

private lemma good : ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ) ∧ 0 < L n := by
  filter_upwards [eventually_ge_atTop 2] with n h
  have one : (1:ℝ)<n := by exact_mod_cast (show 1 < n by omega)
  exact ⟨by linarith,log_pos one⟩

private lemma shift (d : ℕ) : Tendsto (fun n : ℕ => (((n+d:ℕ):ℝ)/(n:ℝ))) atTop (𝓝 1) := by
  have inv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := (tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_const_nhds (x:=(d:ℝ))).mul inv)
  apply Tendsto.congr' _ (by simpa using h)
  filter_upwards [good] with n p
  change 1+(d:ℝ)*(n:ℝ)⁻¹ = _
  push_cast; field_simp [p.1.ne'] <;> ring

lemma shift_log (d : ℕ) : Tendsto (fun n : ℕ => L (n+d)/L n) atTop (𝓝 1) := by
  have a := ((continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp (shift d)).mul (tendsto_inv_atTop_zero.comp log_top)
  apply Tendsto.congr' _ (by simpa using (tendsto_const_nhds (x:=(1:ℝ))).add a)
  filter_upwards [good] with n p
  change 1+log (((n:ℝ)+d)/(n:ℝ))*(L n)⁻¹ = _
  rw [log_div (by push_cast; positivity [p.1]) p.1.ne']
  unfold L at *; push_cast; field_simp [p.2.ne'] <;> ring

theorem factorial_scale : Tendsto (fun n : ℕ => F n/deltaScale n) atTop (𝓝 1) := by
  have inv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have il := tendsto_inv_atTop_zero.comp log_top
  have s := (continuousAt_log (sqrt_pos.mpr pi_pos).ne').tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi
  have lead := (tendsto_const_nhds (x:=(1:ℝ))).sub il
  have middle := ((tendsto_const_nhds (x:=log 2)).mul il).add (tendsto_const_nhds (x:=(1:ℝ)))
  have corr := ((tendsto_const_nhds (x:=(1/2:ℝ))).mul middle).mul inv
  have h := (lead.add corr).add ((s.mul inv).mul il)
  apply Tendsto.congr' _ (by simpa using h)
  filter_upwards [good] with n p
  change 1-(L n)⁻¹+(2:ℝ)⁻¹*(log 2*(L n)⁻¹+1)*(n:ℝ)⁻¹ + log (Stirling.stirlingSeq n)*(n:ℝ)⁻¹*(L n)⁻¹ = _
  have np : 0 < n := by exact_mod_cast p.1
  unfold F deltaScale L at *
  rw [factorial_log np,log_mul (by norm_num : (2:ℝ)≠0) p.1.ne']
  field_simp [p.1.ne',p.2.ne'] <;> ring

private lemma factorial_shift (d : ℕ) :
    Tendsto (fun n : ℕ => F (n+d)/deltaScale n) atTop (𝓝 1) := by
  have h := ((factorial_scale.comp (tendsto_add_atTop_nat d)).mul (shift d)).mul (shift_log d)
  apply Tendsto.congr' _ (by simpa using h)
  filter_upwards [good,(tendsto_add_atTop_nat d).eventually good] with n p p'
  change F (n+d)/deltaScale (n+d)*(((n:ℝ)+d)/n)*(L (n+d)/L n)=_
  unfold deltaScale
  push_cast at p' ⊢
  field_simp [p.1.ne',p.2.ne',p'.1.ne',p'.2.ne'] <;> ring

theorem outer_scale (j : ℕ) : Tendsto (fun n => log (outer j n)/deltaScale n) atTop (𝓝 3) := by
  have inv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := (((tendsto_const_nhds (x:=(5:ℝ))).mul (shift_log 2)).mul inv).add
    ((tendsto_const_nhds (x:=(3:ℝ))).mul (factorial_shift (j+3)))
  apply Tendsto.congr' _ (by simpa using h)
  filter_upwards with n
  have eq : outer j n=(((n+2:ℕ):ℝ))^5*((n+(j+3)).factorial:ℝ)^3 := by
    simp only [outer,start,base,radius,Nat.cast_add,Nat.cast_ofNat]
    rw [show j+n+1+2=n+(j+3) by omega]
  rw [eq,log_mul (by positivity) (by positivity),log_pow,log_pow]
  dsimp [L,F,deltaScale]; ring

end
end RadiusCalibration

namespace ReturnCount
open MeasureTheory Set Filter PlanarExcursion RadialMarks LevelTrace TraceComparison
open FactorialLadder LadderRoutes ReflectedLevels ReflectedWords ShortReturn
open RadialForests ForestWords ForestConcatenation ManyExcursions
open scoped ENNReal Topology
noncomputable section

end
end ReturnCount

namespace TaggedPassages
open MeasureTheory Set PlanarExcursion RadialMarks LevelTrace FactorialLadder LadderRoutes
open ReflectedLevels ReflectedWords ManyExcursions ManyAvoidance ShortReturn
open PointHitting (length)
noncomputable section

end
end TaggedPassages

namespace ScreenedProfiles
open MeasureTheory Set Filter PlanarExcursion RadialMarks FactorialLadder LadderRoutes
open ForestConcatenation RadialForests ManyExcursions ReflectedLevels ReflectedWords ShortReturn
open WindowProfiles ReturnCount
open scoped ENNReal Topology
noncomputable section

end
end ScreenedProfiles

namespace ScreenedPassages
open MeasureTheory Set PlanarExcursion RadialMarks FactorialLadder LadderRoutes
open ForestConcatenation RadialForests ManyExcursions ShortReturn OuterPassages
open ScreenedProfiles WindowProfiles ForestWords
open PointHitting (length)
noncomputable section

lemma firstBit {cs : List ℕ} (f : List (Tree cs)) (q : ℕ) (h : q < f.length) :
    (bits cs f)[boundary f q]?=some true := by
  have eq : bits cs f = bits cs (f.take q) ++ bits cs (f.drop q) := by
    simp only [bits,←List.flatMap_append,List.take_append_drop]
  rw [List.drop_eq_getElem_cons h] at eq
  unfold boundary
  rw [eq,List.getElem?_append_right (by rfl : (bits cs (f.take q)).length ≤ (bits cs (f.take q)).length),Nat.sub_self]
  rfl

end
end ScreenedPassages

namespace OuterCollar
open Real Set Filter PlanarExcursion RadialMarks FactorialLadder LadderRoutes
open ManyExcursions ReflectedLevels ShortReturn RadiusCalibration SuccessfulWalk BranchScaling
open scoped Topology
noncomputable section

def level (j n : ℕ) := j+n+1
def smallR (j n : ℕ) := inner (base n) (level j n)
def ell (n : ℕ) := L (n+2)
def far (j n : ℕ) := outer j n*(2+ell n)^4

lemma ell_pos (n : ℕ) : 0 < ell n := log_pos (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n])
lemma small_ge (j n : ℕ) : 4 ≤ smallR j n := (admissible n).trans (base_le (by linarith [admissible n]) _)

def collar (j n : ℕ) : Collar (base n) (level j n) where
  far := far j n
  gap := by
    change outer j n+1 < outer j n*(2+ell n)^4
    have r : 4 ≤ outer j n := (admissible n).trans (base_le (by linarith [admissible n]) _)
    have m : (2:ℝ)^4 ≤ (2+ell n)^4 := pow_le_pow_left₀ (by norm_num) (by linarith [ell_pos n]) _
    nlinarith [mul_nonneg (show 0 ≤ outer j n by linarith) (sub_nonneg.mpr m)]

end
end OuterCollar

namespace FarThreshold
open Real Filter Set OuterCollar SuccessfulWalk RadiusCalibration BranchScaling FactorialLadder
open scoped Topology
noncomputable section

end
end FarThreshold

namespace QuotaCount
open Real Filter Set MeasureTheory PlanarExcursion RadialMarks FactorialLadder LadderRoutes
open WindowLaw BranchScaling RadiusCalibration SuccessfulWalk
open PointHitting (length length_nonneg length_sq)
open scoped Topology
noncomputable section

def axis (r : ℝ) : Site := ((⌊r⌋₊:ℤ),0)

lemma axis_shell {r : ℝ} (h : 0 ≤ r) : shell r (axis r) := by
  have sq := length_sq (axis r)
  have eq : length (axis r) = (⌊r⌋₊:ℝ) := by
    simp [axis,PlanarExcursion.E,LatticeAnnulus.energy] at sq
    change length (axis r)^2 = (⌊r⌋₊:ℝ)^2 at sq
    exact (sq_eq_sq₀ (length_nonneg _) (by positivity)).mp sq
  have lo := Nat.floor_le h
  have hi := Nat.lt_floor_add_one r
  unfold shell; rw [eq]; constructor <;> linarith

lemma outer_nonneg (j n : ℕ) : 0 ≤ outer j n := (show 0 ≤ base n by unfold base; positivity).trans (base_le (by unfold base; positivity) _)

theorem root_scale {ζ : ℝ} (hp : 0 < ζ) (a : ℕ → ℕ) (hw : ∀ᶠ n : ℕ in atTop, near ζ (n+1) (a n)) :
    Tendsto (fun n => (a n:ℝ)/scale n) atTop (𝓝 ζ) := by
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  have inv := tendsto_inv_atTop_zero.comp t
  have hinv := tendsto_inv_atTop_zero.comp log_top
  have hn : ∀ᶠ n : ℕ in atTop, (0:ℝ)<n ∧ 0 < L n := by
    filter_upwards [eventually_ge_atTop 2] with n n2
    have r : (1:ℝ)<n := by exact_mod_cast (show 1 < n by omega)
    exact ⟨by linarith,log_pos r⟩
  have h1 : Tendsto (fun n : ℕ => ((n:ℝ)+1)/n) atTop (𝓝 1) := by
    have raw := (tendsto_const_nhds (x:=(1:ℝ))).add inv
    apply Tendsto.congr' _ (by simpa using raw)
    filter_upwards [hn] with n h
    change 1+(n:ℝ)⁻¹ = _
    field_simp [h.1.ne'] <;> ring
  have h2 : Tendsto (fun n => scale (n+1)/scale n) atTop (𝓝 1) := by
    have r := (h1.pow 2).mul (RadiusCalibration.shift_log 1)
    apply Tendsto.congr' _ (by simpa using r)
    filter_upwards with n
    change (((n:ℝ)+1)/n)^2*(L (n+1)/L n) = _
    dsimp [scale]; push_cast; ring
  have q : Tendsto (fun n : ℕ => ((n:ℝ)+1)/scale n) atTop (𝓝 0) := by
    have r := (h1.mul inv).mul hinv
    apply Tendsto.congr' _ (by simpa using r)
    filter_upwards with n
    change (((n:ℝ)+1)/n)*(n:ℝ)⁻¹*(L n)⁻¹=_
    dsimp [scale]; ring
  have low := ((tendsto_const_nhds (x:=ζ)).mul h2).sub q
  have hi := ((tendsto_const_nhds (x:=ζ)).mul h2).add q
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using low) (by simpa using hi)
  · filter_upwards [hw,hn] with n h p
    obtain ⟨l,_⟩ := abs_le.mp h
    change ζ*(scale (n+1)/scale n)-((n:ℝ)+1)/scale n ≤ (a n:ℝ)/scale n
    change -((n+1:ℕ):ℝ) ≤ (a n:ℝ)-ζ*scale (n+1) at l; push_cast at l
    rw [←mul_div_assoc,←sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by unfold scale; positivity [p.2])
  · filter_upwards [hw,hn] with n h p
    have u := (abs_le.mp h).2
    change (a n:ℝ)/scale n ≤ ζ*(scale (n+1)/scale n)+((n:ℝ)+1)/scale n
    change (a n:ℝ)-ζ*scale (n+1) ≤ ((n+1:ℕ):ℝ) at u; push_cast at u
    rw [←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by unfold scale; positivity [p.2])

end
end QuotaCount

namespace GlobalScale
open Real Filter Set PlanarExcursion RadialMarks FactorialLadder LadderRoutes
open ShortReturn RadiusCalibration SuccessfulChain SuccessfulWalk BranchScaling OuterCollar WindowLaw
open scoped Topology
noncomputable section

end
end GlobalScale

namespace ExcursionCover
open MeasureTheory Filter Set PlanarExcursion AnnulusScale Erdos1164 Erdos1165
open scoped Topology
noncomputable section

/-- An uncensored trip first hits the closed inner disc, then reaches the
launch radius. No far boundary or time limit enters this definition. -/
def trip (r s : ℝ) (z : Site) (w : Path) (k : ℕ) :=
  ∃ j ≤ k, E (S z j w) ≤ r^2 ∧ (∀ i < j, r^2 < E (S z i w)) ∧
    s^2 ≤ E (S z k w) ∧ ∀ i, j ≤ i → i < k → E (S z i w) < s^2

/-- Exact endpoint of a sequence of uncensored trips. From the origin the
first trip is just the initial outward passage. -/
def endsAt (r s : ℝ) : ℕ → Site → Path → ℕ → Prop
  | 0, _, _, t => t = 0
  | k+1, z, w, t => ∃ j u, t = j+u ∧ trip r s z w j ∧
      endsAt r s k (S z j w) (WalkRestart.future j w) u

private def stays (R : ℝ) (z : Site) (w : Path) (t : ℕ) :=
  ∀ i ≤ t, E (S z i w) < R^2

private lemma drop_censor {r s R : ℝ} {z : Site} {w : Path} {k : ℕ}
    (h : completedAt r s R z w k) : trip r s z w k := by
  obtain ⟨j,hj,hi,ho,hf⟩ := h
  exact ⟨j,hj,hi.1,fun i h => (hi.2 i h).1,ho,hf⟩

private lemma add_censor {r s R : ℝ} {z : Site} {w : Path} {k : ℕ}
    (h : trip r s z w k) (safe : stays R z w k) : completedAt r s R z w k := by
  obtain ⟨j,hj,hi,hp,ho,hf⟩ := h
  exact ⟨j,hj,⟨hi,fun i h => ⟨hp i h,safe i (by omega)⟩⟩,ho,hf⟩

private lemma safe_trip {r s R : ℝ} {z : Site} {w : Path} {k : ℕ} (hs : 0 ≤ s) (gap : s+1 < R)
    (h : completedAt r s R z w k) (shell : onShell s (S z k w)) : stays R z w k := by
  have hbig : (s+1)^2 < R^2 := (sq_lt_sq₀ (by linarith) (by linarith)).mpr gap
  have hsR : s^2 < R^2 := (sq_lt_sq₀ hs (by linarith)).mpr (by linarith)
  obtain ⟨j,hj,hi,ho,hf⟩ := h
  intro i hik
  rcases hik.lt_or_eq with hk | rfl
  · by_cases hij : i < j
    · exact (hi.2 i hij).2
    · exact (hf i (by omega) hk).trans hsR
  · exact shell.2.trans_lt hbig

private lemma rounds_step {r s R : ℝ} {z : Site} {w : Path} {k : ℕ} :
    w ∈ rounds r s R (k+1) z ↔ ∃ j, completedAt r s R z w j ∧ onShell s (S z j w) ∧
      WalkRestart.future j w ∈ rounds r s R k (S z j w) :=
  PlanarExcursion.rounds_step_iff

theorem rounds_iff_endsAt {r s R : ℝ} (hr : 0 ≤ r) (hrs : r < s) (gap : s+1 < R)
    (k : ℕ) (z : Site) (w : Path) (hz : E z < R^2) (hw : ∀ i, w i ∈ steps) :
    w ∈ rounds r s R k z ↔ ∃ t, endsAt r s k z w t ∧ stays R z w t := by
  induction k generalizing z w with
  | zero =>
    change True ↔ ∃ t, t=0 ∧ _
    simp [stays, S, position_zero, hz]
  | succ k ih =>
    rw [rounds_step]
    constructor
    · rintro ⟨j,hj,hsh,hk⟩
      have hsafe := safe_trip (hr.trans hrs.le) gap hj hsh
      obtain ⟨u,hu,hs⟩ := (ih (S z j w) (WalkRestart.future j w) (hsafe j le_rfl) (fun i => hw _)).mp hk
      refine ⟨j+u,⟨j,u,rfl,drop_censor hj,hu⟩,?_⟩
      intro i hi
      by_cases h : i ≤ j
      · exact hsafe i h
      · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : j ≤ i)
        rw [restart]
        exact hs v (by omega)
    · rintro ⟨t,⟨j,u,rfl,hj,hu⟩,hs⟩
      have hc := add_censor hj (fun i hi => hs i (by omega))
      have hsh := PlanarExcursion.shell_of_completed hr hrs hw hc
      refine ⟨j,hc,hsh,(ih (S z j w) (WalkRestart.future j w) (hs j (by omega)) (fun i => hw _)).mpr ⟨u,hu,?_⟩⟩
      intro i hi
      rw [← restart z j i w]
      exact hs (j+i) (by omega)

private abbrev increment (i : ℕ) (w : Path) := w i
def cover (n t : ℕ) (w : Path) := Covers increment t w (openDisc n)
def count (c : ℝ) (n : ℕ) := ⌊c*quota n⌋₊ + 1

/-- The disc is covered before the indicated uncensored excursion endpoint. -/
def early (c : ℝ) (n : ℕ) : Set Path :=
  {w | ∃ m, cover n m w ∧ ¬∃ t ≤ m, endsAt (2*n) (launch n) (count c n) 0 w t}

/-- The uncensored excursion endpoint is reached while the disc is still uncovered. -/
def late (c : ℝ) (n : ℕ) : Set Path :=
  {w | ∃ t, endsAt (2*n) (launch n) (count c n) 0 w t ∧ ¬ cover n t w}

end
end ExcursionCover

namespace WitnessTrip
open Set PlanarExcursion ExcursionCover
noncomputable section

/-- A walk visits the two regions in alternating order k times by t. -/
def passages (r s : ℝ) (k : ℕ) (z : Site) (w : Path) (t : ℕ) :=
  ∃ u v : ℕ → ℕ, ∀ i < k, u i ≤ v i ∧ v i ≤ t ∧ E (S z (u i) w) ≤ r^2 ∧
    s^2 ≤ E (S z (v i) w) ∧ (i+1 < k → v i ≤ u (i+1))

private lemma first_trip {r s : ℝ} {z : Site} {w : Path} {a b : ℕ}
    (hab : a ≤ b) (ha : E (S z a w) ≤ r^2) (hb : s^2 ≤ E (S z b w)) :
    ∃ j ≤ b, trip r s z w j := by
  classical
  have hitInner : ∃ i, E (S z i w) ≤ r^2 := ⟨a,ha⟩
  let i := Nat.find hitInner
  have hia : i ≤ a := Nat.find_min' hitInner ha
  have hitOuter : ∃ j, i ≤ j ∧ s^2 ≤ E (S z j w) := ⟨b,by omega,hb⟩
  let j := Nat.find hitOuter
  obtain ⟨hij,hj⟩ := Nat.find_spec hitOuter
  exact ⟨j,Nat.find_min' hitOuter ⟨by omega,hb⟩,i,hij,Nat.find_spec hitInner,
    fun l hl => lt_of_not_ge (Nat.find_min hitInner hl),hj,
    fun l hil hlj => lt_of_not_ge (fun h => Nat.find_min hitOuter hlj ⟨hil,h⟩)⟩

private lemma passages_succ (r s : ℝ) (k : ℕ) (z : Site) (w : Path) (t : ℕ) :
    passages r s (k+1) z w t ↔ ∃ j ≤ t, trip r s z w j ∧
      passages r s k (S z j w) (WalkRestart.future j w) (t-j) := by
  constructor
  · rintro ⟨u,v,h⟩
    obtain ⟨huv,hv,hi,ho,hord⟩ := h 0 (by omega)
    obtain ⟨j,hj,htrip⟩ := first_trip huv hi ho
    refine ⟨j,hj.trans hv,htrip,fun i => u (i+1)-j,fun i => v (i+1)-j,?_⟩
    intro i hik
    obtain ⟨huv',hv',hi',ho',hord'⟩ := h (i+1) (by omega)
    have mono (a : ℕ) (ha : a+1 < k+1) : u a ≤ u (a+1) :=
      (h a (by omega)).1.trans ((h a (by omega)).2.2.2.2 ha)
    have chain : ∀ b : ℕ, b < k → u 1 ≤ u (b+1) := by
      intro b
      induction b with
      | zero => intro _; exact le_rfl
      | succ b ih => intro hb; exact (ih (by omega)).trans (mono _ (by omega))
    have hle := chain i hik
    have hj1 : j ≤ u 1 := hj.trans (hord (by omega))
    have aeq : j + (u (i+1)-j) = u (i+1) := by omega
    have beq : j + (v (i+1)-j) = v (i+1) := by omega
    dsimp only
    refine ⟨by omega,by omega,?_,?_,fun hnext => ?_⟩
    · rw [← restart, aeq]; exact hi'
    · rw [← restart, beq]; exact ho'
    · exact Nat.sub_le_sub_right (hord' (by omega)) _
  · rintro ⟨j,hjt,⟨a,haj,hi,_,ho,_⟩,u,v,h⟩
    let U : ℕ → ℕ := Nat.rec a (fun l _ => j+u l)
    let V : ℕ → ℕ := Nat.rec j (fun l _ => j+v l)
    refine ⟨U,V,?_⟩
    rintro (_|i) hiK
    · exact ⟨haj,hjt,hi,ho,fun _ => Nat.le_add_right _ _⟩
    · obtain ⟨huv,hv,hi',ho',hord⟩ := h i (by omega)
      exact ⟨Nat.add_le_add_left huv _,by change j+v i ≤ t; omega,
        by change E (S z (j+u i) w) ≤ _; rw [restart]; exact hi',
        by change _ ≤ E (S z (j+v i) w); rw [restart]; exact ho',
        fun hl => Nat.add_le_add_left (hord (by omega)) _⟩

theorem passages_iff {r s : ℝ} (k : ℕ) (z : Site) (w : Path) (t : ℕ) :
    passages r s k z w t ↔ ∃ m ≤ t, endsAt r s k z w m := by
  induction k generalizing z w t with
  | zero =>
    constructor
    · intro _; exact ⟨0,Nat.zero_le _,rfl⟩
    · intro _; exact ⟨fun _ => 0,fun _ => 0,by omega⟩
  | succ k ih =>
    rw [passages_succ]
    constructor
    · rintro ⟨j,hj,ht,hp⟩
      obtain ⟨m,hm,he⟩ := (ih _ _ _).mp hp
      exact ⟨j+m,by omega,j,m,rfl,ht,he⟩
    · rintro ⟨m,hm,j,u,rfl,hj,hu⟩
      exact ⟨j,by omega,hj,(ih _ _ _).mpr ⟨u,by omega,hu⟩⟩

end
end WitnessTrip

namespace GlobalPassages
open Set Filter PlanarExcursion RadialMarks ScreenedPassages
open PointHitting (length length_nonneg length_sq length_sub_le)
noncomputable section

lemma length_neg (z : Site) : length (-z) = length z := by
  apply (sq_eq_sq₀ (length_nonneg _) (length_nonneg _)).mp
  simp [length_sq,E,LatticeAnnulus.energy]

lemma length_zero : length (0 : Site)=0 := by
  have h := length_sq (0 : Site)
  simp [E,LatticeAnnulus.energy] at h
  exact h

def schedule (B s T : ℝ) (k : ℕ) (z : Site) : Set Path :=
  {w | ∃ J : Finset ℕ, k≤J.card ∧ ∃ u v : ℕ → ℕ,
    (∀ q ∈ J, u q<v q ∧ length (S z (u q) w) ≤ s+1 ∧ T ≤ length (S z (v q) w)) ∧
    (∀ q ∈ J, ∀ r ∈ J, q<r → v q<u r) ∧
    ∀ q ∈ J, ∀ i ≤ v q, B-1 ≤ length (S z i w)}

theorem from_schedule {B s T r R : ℝ} {k t₀ : ℕ} {x : Site} {w : Path}
    (guard : 1 < B) (wide : 0 ≤ R) (near : s+1+length x ≤ r) (far : R+length x ≤ T)
    (hk : 0 < k)
    (early : ∀ i<t₀, S 0 i w ≠ x)
    (later : WalkRestart.future t₀ w ∈ schedule B s T k (S 0 t₀ w-x)) :
    ∃ t, ExcursionCover.endsAt r R k 0 w t ∧ ∀ i≤t, S 0 i w ≠ x := by

  classical
  obtain ⟨J,size,u,v,vis,order,away⟩ := later
  let ix := fun i : ℕ => if h : i < J.card then J.orderEmbOfFin rfl ⟨i,h⟩ else 0
  have mem (i : ℕ) (hi : i<k) : ix i ∈ J := by simp [ix,hi.trans_le size,Finset.orderEmbOfFin_mem]
  have inc (i j : ℕ) (hij : i<j) (hj : j<k) : ix i < ix j := by
    simp only [ix,dif_pos ((hij.trans hj).trans_le size),dif_pos (hj.trans_le size)]
    exact (J.orderEmbOfFin rfl).strictMono (show (⟨i,_⟩ : Fin J.card) < ⟨j,_⟩ from hij)
  have tr (a : ℕ) : S (S 0 t₀ w-x) a (WalkRestart.future t₀ w) = S 0 (t₀+a) w-x := by
    rw [restart]; unfold S; abel
  let last := ix (k-1)
  have endMem : last ∈ J := mem (k-1) (by omega)
  let stop := t₀+v last
  have ps : WitnessTrip.passages r R k 0 w stop := by
    refine ⟨fun i => t₀+u (ix i),fun i => t₀+v (ix i),?_⟩
    intro i hi
    obtain ⟨uv,inner,outer⟩ := vis (ix i) (mem i hi)
    have before : v (ix i) ≤ v last := by
      rcases (show i ≤ k-1 by omega).lt_or_eq with lt | eq
      · exact ((order _ (mem i hi) _ endMem (inc _ _ lt (by omega))).trans (vis _ endMem).1).le
      · rw [eq]
    have upper := inner
    rw [tr] at upper outer
    let a := S 0 (t₀+u (ix i)) w
    have au : length a ≤ length (a-x)+length x := by
      simpa [length_neg] using (length_sub_le (a-x) (-x))
    have lo : length a ≤ r := by change length (a-x) ≤ s+1 at upper; linarith
    have up := length_sub_le (S 0 (t₀+v (ix i)) w) x
    have ge : R ≤ length (S 0 (t₀+v (ix i)) w) := by linarith
    exact ⟨Nat.add_le_add_left uv.le _,Nat.add_le_add_left before _,
      by simpa only [length_sq,a] using pow_le_pow_left₀ (length_nonneg a) lo 2,
      by simpa only [length_sq] using pow_le_pow_left₀ wide ge 2,
      fun h => Nat.add_le_add_left (order _ (mem i hi) _ (mem _ h) (inc _ _ (by omega) h)).le _⟩
  obtain ⟨t,ht,ends⟩ := (WitnessTrip.passages_iff k 0 w stop).mp ps
  refine ⟨t,ends,?_⟩
  intro i hi
  by_cases pre : i<t₀
  · exact early i pre
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt pre)
  have ha : a ≤ v last := by dsimp [stop] at ht; omega
  have safe := away _ endMem a ha
  rw [tr] at safe
  intro eq; rw [eq,sub_self,length_zero] at safe; linarith

end
end GlobalPassages

namespace ScreenedLimit
open MeasureTheory Set Filter Real PlanarExcursion RadialMarks LadderRoutes
open WindowLaw WindowProfiles ShortReturn ScreenedProfiles SuccessfulChain SuccessfulWalk OuterCollar RadiusCalibration
open scoped Topology
noncomputable section

end
end ScreenedLimit

namespace EntranceMass
open MeasureTheory Set Filter Real PlanarExcursion RadialMarks LevelTrace
open WindowProfiles ScreenedProfiles WindowLaw RadiusCalibration SuccessfulWalk
open scoped Topology ENNReal
noncomputable section

end
end EntranceMass

namespace ReturnKernel
open Set MeasureTheory PlanarExcursion RadialMarks LevelTrace
open PointHitting (length)
open scoped ENNReal
noncomputable section

abbrev Kernel := (i : ℕ × Site) → Set (Fin i.1 → Site)

def bind (K : Kernel) (A : Site → Set Path) : Set Path :=
  ⋃ i : ℕ × Site, WalkRestart.past i.1 ⁻¹' K i ∩ WalkRestart.future i.1 ⁻¹' A i.2

lemma measurable (K : Kernel) (A : Site → Set Path) (m : ∀ y, MeasurableSet (A y)) : MeasurableSet (bind K A) := by
  apply MeasurableSet.iUnion; intro i
  exact ((Set.to_countable _).measurableSet.preimage (by unfold WalkRestart.past; fun_prop)).inter
    ((m _).preimage (by unfold WalkRestart.future; fun_prop))

lemma bounds (K : Kernel) (A : Site → Set Path) (m : ∀ y, MeasurableSet (A y))
    (dis : Pairwise (fun i j : ℕ × Site => Disjoint (WalkRestart.past i.1 ⁻¹' K i) (WalkRestart.past j.1 ⁻¹' K j)))
    {p q a : ℝ} (pp : 0≤p) (pq : 0≤q) (pa : 0≤a)
    (total : (∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' K i))=ENNReal.ofReal a)
    (h : ∀ i, K i ≠ ∅ → p ≤ μ.real (A i.2) ∧ μ.real (A i.2) ≤ q) :
    a*p ≤ μ.real (bind K A) ∧ μ.real (bind K A) ≤ a*q := by
  have b := WalkRestart.after_stopping_bounds stepLaw (fun i : ℕ × Site => i.1) K (fun i => A i.2)
    (fun i => (Set.to_countable _).measurableSet) (fun i => m _) dis (ENNReal.ofReal p) (ENNReal.ofReal q) (by
      intro i hi; obtain ⟨l,u⟩ := h i hi
      have l' := ENNReal.ofReal_le_ofReal l
      have u' := ENNReal.ofReal_le_ofReal u
      simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at l' u'
      exact ⟨l',u'⟩)
  dsimp only at b
  change (∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' K i))*ENNReal.ofReal p ≤ μ (bind K A) ∧ μ (bind K A) ≤ (∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' K i))*ENNReal.ofReal q at b
  rw [total] at b
  exact ⟨by simpa [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal pa,ENNReal.toReal_ofReal pp] using ENNReal.toReal_mono (measure_ne_top _ _) b.1,
    by simpa [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal pa,ENNReal.toReal_ofReal pq] using ENNReal.toReal_mono (by finiteness) b.2⟩

lemma back {s : ℝ} (hs : 2<s) (z : Site) (hz : s≤length z) (A : Site → Set Path) (meas : ∀ y, MeasurableSet (A y))
    {p q : ℝ} (pp : 0≤p) (pq : 0≤q) (h : ∀ y, shell s y → p ≤ μ.real (A y) ∧ μ.real (A y) ≤ q) :
    p ≤ μ.real (bind (InwardReturn.label s z) A) ∧ μ.real (bind (InwardReturn.label s z) A) ≤ q := by
  simpa using bounds (InwardReturn.label s z) A meas (InwardReturn.disjoint s z) pp pq zero_le_one
    (by simpa using InwardReturn.mass_one hs z hz) (fun i hi =>
      let ⟨_,v⟩ := Set.nonempty_iff_ne_empty.mpr hi
      h i.2 v.2.2)

lemma out (h : Hop) (hb : h.inward=false) (z : Site) (hz : shell h.middle z) (A : Site → Set Path)
    (meas : ∀ y, MeasurableSet (A y)) {p q : ℝ} (pp : 0≤p) (pq : 0≤q)
    (mass : 0 ≤ LatticeAnnulus.outerFirst h.inner h.outer z.1 z.2)
    (valid : ∀ y, shell h.outer y → p ≤ μ.real (A y) ∧ μ.real (A y) ≤ q) :
    let prob := LatticeAnnulus.outerFirst h.inner h.outer z.1 z.2
    prob*p ≤ μ.real (bind (LevelTrace.label h z) A) ∧ μ.real (bind (LevelTrace.label h z) A) ≤ prob*q :=
  bounds _ _ meas (disjoint_labels h z) pp pq mass (by simpa [hb] using mass_eq h z hz) (fun i hi =>
    let ⟨_,v⟩ := Set.nonempty_iff_ne_empty.mpr hi
    valid i.2 (by simpa [dest,hb] using v.2.2))

end
end ReturnKernel

namespace MarkedWord
open MeasureTheory Set PlanarExcursion RadialMarks LadderRoutes ReflectedLevels ReflectedWords
open scoped ENNReal
noncomputable section

structure Test {B : ℝ} (hB : 4≤B) (cap : ℕ) where
  label : Site → ReturnKernel.Kernel
  sub : ∀ z i, label z i ⊆ record hB cap cap true z i

def tail (J : ℕ → Bool) := fun i => J (i+1)
def num (J : ℕ → Bool) (k : ℕ) := (List.ofFn (fun i : Fin k => J i)).count true

lemma num_succ (J : ℕ → Bool) (k : ℕ) : num J (k+1) = (if J 0 then 1 else 0) + num (tail J) k := by
  rw [num,List.ofFn_succ]; cases h : J 0 <;> simp [h,num,tail,Nat.add_comm]

def allowed (cap : ℕ) : ℕ → List Bool → (ℕ → Bool) → Prop
  | _,[],_ => True
  | j,b::bs,J => (J 0=true → j=cap ∧ b=true) ∧ allowed cap (move j b) bs (tail J)

def step {B : ℝ} {hB : 4≤B} {cap : ℕ} (P : Test hB cap) (j : ℕ) (b t : Bool) (z : Site) : ReturnKernel.Kernel :=
  if t then P.label z else record hB cap j b z

def event {B : ℝ} {hB : 4≤B} {cap : ℕ} (P : Test hB cap) : ℕ → List Bool → (ℕ → Bool) → Site → Set Path
  | _,[],_,_ => univ
  | j,b::bs,J,z => ReturnKernel.bind (step P j b (J 0) z) (event P (move j b) bs (tail J))

lemma measurable {B : ℝ} {hB : 4≤B} {cap : ℕ} (P : Test hB cap) (j : ℕ) (bs : List Bool) (J : ℕ → Bool) (z : Site) :
    MeasurableSet (event P j bs J z) := by
  induction bs generalizing j J z with
  | nil => exact MeasurableSet.univ
  | cons b bs ih => exact ReturnKernel.measurable _ _ (ih _ _)

lemma step_subset {B : ℝ} {hB : 4≤B} {cap : ℕ} (P : Test hB cap) (j : ℕ) (b t : Bool) (ok : t=true → j=cap ∧ b=true) (z : Site) (i) :
    step P j b t z i ⊆ record hB cap j b z i := by
  cases t with
  | false => rfl
  | true => obtain ⟨rfl,rfl⟩ := ok rfl; exact P.sub z i

private lemma disjoint_record {B : ℝ} {hB : 4≤B} (cap j : ℕ) (b : Bool) (z : Site) :
    Pairwise (fun i l : ℕ × Site => Disjoint (WalkRestart.past i.1 ⁻¹' record hB cap j b z i) (WalkRestart.past l.1 ⁻¹' record hB cap j b z l)) :=
  fun i l ne => (kernel hB cap).disj (j,z) (show (b,i) ≠ (b,l) from fun e => ne (Prod.mk.inj e).2)

theorem intersection {B : ℝ} {hB : 4≤B} {cap : ℕ} (P : Test hB cap) (j : ℕ) (bs : List Bool) (J K : ℕ → Bool)
    (v : allowed cap j bs J) (w : allowed cap j bs K) (z : Site) :
    event P j bs J z ∩ event P j bs K z = event P j bs (fun i => J i || K i) z := by
  induction bs generalizing j J K z with
  | nil => simp [event]
  | cons b bs ih =>
    have subJ := step_subset P j b (J 0) v.1 z
    have subK := step_subset P j b (K 0) w.1 z
    have both (i) : step P j b (J 0) z i ∩ step P j b (K 0) z i = step P j b (J 0 || K 0) z i := by
      cases ej : J 0 <;> cases ek : K 0 <;> simp [step]
      · simpa [ek,step] using subK i
      · simpa [ej,step] using subJ i
    ext path
    constructor
    · rintro ⟨left,right⟩
      obtain ⟨i,p,q⟩ := Set.mem_iUnion.mp left
      obtain ⟨l,p',q'⟩ := Set.mem_iUnion.mp right
      obtain rfl : i=l := by
        by_contra ne
        exact Set.disjoint_left.mp (disjoint_record (hB:=hB) cap j b z ne) (subJ _ p) (subK _ p')
      have base := (ih (move j b) (tail J) (tail K) v.2 w.2 i.2)
      exact Set.mem_iUnion.mpr ⟨i,both i ▸ ⟨p,p'⟩,base ▸ ⟨q,q'⟩⟩
    · intro all
      obtain ⟨i,p,q⟩ := Set.mem_iUnion.mp all
      have joined : WalkRestart.past i.1 path ∈ step P j b (J 0) z i ∩ step P j b (K 0) z i := by rw [both]; exact p
      have kids : WalkRestart.future i.1 path ∈ event P (move j b) bs (tail J) i.2 ∩ event P (move j b) bs (tail K) i.2 := by
        rw [ih _ _ _ v.2 w.2]; exact q
      exact ⟨Set.mem_iUnion.mpr ⟨i,joined.1,kids.1⟩,Set.mem_iUnion.mpr ⟨i,joined.2,kids.2⟩⟩

theorem bounds {B : ℝ} {hB : 4≤B} {cap : ℕ} (P : Test hB cap) (e : err B ≤ 1)
    (p q : ℝ≥0∞) (test : ∀ z, shell (start B cap) z →
      p ≤ ∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' P.label z i) ∧ (∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' P.label z i)) ≤ q)
    (j : ℕ) (bs : List Bool) (J : ℕ → Bool) (ok : safe j bs) (v : allowed cap j bs J) (z : Site) (hz : shell (start B j) z) :
    let W := ENNReal.ofReal (product (idealW hB cap) j bs)
    let lo := ENNReal.ofReal (1-err B)
    let hi := ENNReal.ofReal (1+err B)
    p^(num J bs.length)*lo^bs.length*W ≤ μ (event P j bs J z) ∧
      μ (event P j bs J z) ≤ q^(num J bs.length)*hi^bs.length*W := by
  induction bs generalizing j J z with
  | nil => simp [event,num,product]
  | cons b bs ih =>
    let lo := ENNReal.ofReal (1-err B)
    let hi := ENNReal.ofReal (1+err B)
    let a := ENNReal.ofReal (idealW hB cap j b)
    let W := ENNReal.ofReal (product (idealW hB cap) (move j b) bs)
    let R := step P j b (J 0) z
    let m := ∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' R i)
    have sub := step_subset P j b (J 0) v.1 z
    have bnd := WalkRestart.after_stopping_bounds stepLaw (fun i : ℕ × Site => i.1) R (fun i => event P (move j b) bs (tail J) i.2)
      (fun _ => (Set.to_countable _).measurableSet) (fun _ => measurable _ _ _ _ _)
      (fun i l ne => (disjoint_record (hB:=hB) cap j b z ne).mono (fun _ h => sub _ h) (fun _ h => sub _ h))
      (p^(num (tail J) bs.length)*lo^bs.length*W) (q^(num (tail J) bs.length)*hi^bs.length*W) (by
        intro i nz
        apply ih _ _ ok.2 v.2
        exact next_valid hB cap j b ok.1 z i (Set.nonempty_iff_ne_empty.mp ((Set.nonempty_iff_ne_empty.mpr nz).mono (sub i))))
    let d : ℕ := if J 0 then 1 else 0
    have edge : p^d*lo*a ≤ m ∧ m ≤ q^d*hi*a := by
      cases h : J 0 with
      | false =>
        have base := mass_bounds hB cap j b z hz
        dsimp only at base
        simpa [d,R,m,step,h,lo,hi,a,MarkedRestart.mass,ReflectedLevels.kernel,ENNReal.ofReal_mul' (ideal_nonneg hB cap j b)] using base
      | true =>
        obtain ⟨rfl,rfl⟩ := v.1 h
        have l : lo≤1 := by dsimp [lo]; rw [←ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [err_nonneg hB])
        have u : 1≤hi := by dsimp [hi]; rw [←ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [err_nonneg hB])
        have v := test z hz
        simpa [d,R,m,step,h,a,idealW] using And.intro ((mul_le_of_le_one_right (bot_le : 0≤p) l).trans v.1) (v.2.trans (le_mul_of_one_le_right (bot_le : 0≤q) u))
    change m*(p^(num (tail J) bs.length)*lo^bs.length*W) ≤ μ (event P j (b::bs) J z) ∧ μ (event P j (b::bs) J z) ≤ m*(q^(num (tail J) bs.length)*hi^bs.length*W) at bnd
    dsimp only
    simp only [List.length_cons,num_succ,pow_add,pow_succ',product,ENNReal.ofReal_mul' (product_nonneg _ (ideal_nonneg _ _) _ _)]
    constructor
    · convert (mul_le_mul_of_nonneg_right edge.1 (by positivity)).trans bnd.1 using 1 <;> try dsimp [d,a,W,lo]
      all_goals ac_rfl
    · convert bnd.2.trans (mul_le_mul_of_nonneg_right edge.2 (by positivity)) using 1 <;> try dsimp [d,a,W,hi]
      all_goals ac_rfl

end
end MarkedWord

namespace CollarCycles
open Set Filter MeasureTheory Real PlanarExcursion RadialMarks LevelTrace
open PointHitting (length)
noncomputable section

def leg (h : Hop) (u : ℝ) (z : Site) (A : Site → Set Path) :=
  ReturnKernel.bind (LevelTrace.label h z) fun y => ReturnKernel.bind (InwardReturn.label u y) A

def cycles (h g : Hop) (u : ℝ) : ℕ → Site → Set Path
  | 0,_ => univ
  | k+1,z => leg h u z (cycles g g u k)

lemma measurable (h g : Hop) (u : ℝ) (k : ℕ) (z : Site) : MeasurableSet (cycles h g u k z) := by
  induction k generalizing h z with
  | zero => exact MeasurableSet.univ
  | succ k ih => exact ReturnKernel.measurable _ _ (fun y => ReturnKernel.measurable _ _ (ih g))

def law (h : Hop) (z : Site) := LatticeAnnulus.outerFirst h.inner h.outer z.1 z.2

lemma leg_bounds (h : Hop) (hb : h.inward=false) {u : ℝ} (hu : 2 < u) (gap : u+1 ≤ h.outer)
    (z : Site) (hz : shell h.middle z) (hm : 0 ≤ law h z) (A : Site → Set Path) (m : ∀ y, MeasurableSet (A y)) {p q : ℝ}
    (pp : 0≤p) (pq : 0≤q) (v : ∀ y, shell u y → p ≤ μ.real (A y) ∧ μ.real (A y) ≤ q) :
    law h z*p ≤ μ.real (leg h u z A) ∧ μ.real (leg h u z A) ≤ law h z*q := by
  apply ReturnKernel.out h hb z hz _ (fun y => ReturnKernel.measurable _ _ m) pp pq hm
  intro y hy
  exact ReturnKernel.back hu y (by linarith [hy.1]) A m pp pq v

theorem power (g : Hop) (gb : g.inward=false) (hu : 2<g.middle) (k : ℕ) {p q : ℝ} (pp : 0≤p) (pq : 0≤q)
    (v : ∀ y, shell g.middle y → p ≤ law g y ∧ law g y ≤ q)
    (z : Site) (hz : shell g.middle z) :
    p^k ≤ μ.real (cycles g g g.middle k z) ∧ μ.real (cycles g g g.middle k z) ≤ q^k := by
  induction k generalizing z with
  | zero => simp [cycles]
  | succ k ih =>
    have mass := v z hz
    have raw := leg_bounds g gb hu g.outerGap.le z hz (pp.trans mass.1) (cycles g g g.middle k)
      (measurable _ _ _ _) (pow_nonneg pp _) (pow_nonneg pq _) ih
    rw [pow_succ',pow_succ']
    exact ⟨(mul_le_mul_of_nonneg_right mass.1 (pow_nonneg pp _)).trans raw.1,
      raw.2.trans (mul_le_mul_of_nonneg_right mass.2 (pow_nonneg pq _))⟩

theorem bounds (h g : Hop) (hb : h.inward=false) (gb : g.inward=false) (hu : 2<g.middle) (gap : g.middle+1 ≤ h.outer)
    (k : ℕ) {l u p q : ℝ} (lp : 0≤l) (pp : 0≤p) (pq : 0≤q)
    (v : ∀ y, shell g.middle y → p ≤ law g y ∧ law g y ≤ q)
    (z : Site) (hz : shell h.middle z) (hz' : l ≤ law h z ∧ law h z ≤ u) :
    l*p^k ≤ μ.real (cycles h g g.middle (k+1) z) ∧ μ.real (cycles h g g.middle (k+1) z) ≤ u*q^k := by
  have raw := leg_bounds h hb hu gap z hz (lp.trans hz'.1) (cycles g g g.middle k) (measurable _ _ _ _)
    (pow_nonneg pp _) (pow_nonneg pq _) (power g gb hu k pp pq v)
  exact ⟨(mul_le_mul_of_nonneg_right hz'.1 (pow_nonneg pp _)).trans raw.1,
    raw.2.trans (mul_le_mul_of_nonneg_right hz'.2 (pow_nonneg pq _))⟩

end
end CollarCycles

namespace CyclePrefix
open Set Filter MeasureTheory PlanarExcursion RadialMarks LevelTrace CollarCycles
open PointHitting (length)
noncomputable section

private lemma shorter {a d : ℕ} {w v : Path} (p : WalkRestart.past d w=WalkRestart.past d v) (le : a≤d) :
    WalkRestart.past a w=WalkRestart.past a v := by
  funext i; exact congrFun p ⟨i.val,i.isLt.trans_le le⟩

private lemma shiftEq {a d : ℕ} {w v : Path} (p : WalkRestart.past d w=WalkRestart.past d v) :
    WalkRestart.past (d-a) (WalkRestart.future a w)=WalkRestart.past (d-a) (WalkRestart.future a v) := by
  funext i
  exact congrFun p ⟨a+i.val,by have := i.isLt; omega⟩

lemma stable (h g : Hop) (same : h.inner=g.inner) (u : ℝ) (protect : h.inner<u) (k : ℕ) (z : Site) (d : ℕ)
    {w v : Path} (touch : length (S z d w) ≤ h.inner) (p : WalkRestart.past d w=WalkRestart.past d v)
    (hw : w ∈ cycles h g u k z) : v ∈ cycles h g u k z := by
  induction k generalizing h z d w v with
  | zero => trivial
  | succ k ih =>
    obtain ⟨⟨a,y⟩,first,rest⟩ := Set.mem_iUnion.mp hw
    obtain ⟨⟨b,y'⟩,back,tail⟩ := Set.mem_iUnion.mp rest
    obtain ⟨⟨_,pre⟩,endA,_⟩ := LevelTrace.label_iff.mp first
    obtain ⟨⟨_,preB⟩,endB,_⟩ := InwardReturn.label_iff.mp back
    change S z a w = y at endA
    change S y b (WalkRestart.future a w) = y' at endB
    have ad : a≤d := by by_contra! no; exact (pre d no).1.not_ge touch
    have hitA : length (S y (d-a) (WalkRestart.future a w)) ≤ h.inner := by
      rw [←endA,←restart,Nat.add_sub_of_le ad]; exact touch
    have bd : b≤d-a := by by_contra! no; exact (preB _ no).not_ge (hitA.trans protect.le)
    have hitB : length (S y' (d-a-b) (WalkRestart.future b (WalkRestart.future a w))) ≤ g.inner := by
      rw [←endB,←restart,Nat.add_sub_of_le bd,←same]; exact hitA
    have eqA := shiftEq (a:=a) p
    have eqB := shiftEq (a:=b) eqA
    have first' : v ∈ WalkRestart.past a ⁻¹' LevelTrace.label h z (a,y) := by
      change WalkRestart.past a v ∈ LevelTrace.label h z (a,y); rw [←shorter p ad]; exact first
    have back' : WalkRestart.future a v ∈ WalkRestart.past b ⁻¹' InwardReturn.label u y (b,y') := by
      change WalkRestart.past b (WalkRestart.future a v) ∈ InwardReturn.label u y (b,y'); rw [←shorter eqA bd]; exact back
    exact Set.mem_iUnion.mpr ⟨(a,y),first',Set.mem_iUnion.mpr ⟨(b,y'),back',ih g rfl (same ▸ protect) _ _ hitB eqB tail⟩⟩

def label (h g : Hop) (u : ℝ) (k : ℕ) (z : Site) (i : ℕ × Site) : Set (Fin i.1 → Site) :=
  InwardReturn.label h.inner z i ∩ {v | PlanarExcursion.extend v ∈ cycles h g u k z}

lemma marked_iff (h g : Hop) (same : h.inner=g.inner) (u : ℝ) (protect : h.inner<u) (k : ℕ) (z : Site)
    (i : ℕ × Site) (w : Path) :
    w ∈ WalkRestart.past i.1 ⁻¹' label h g u k z i ↔
      w ∈ WalkRestart.past i.1 ⁻¹' InwardReturn.label h.inner z i ∧ w ∈ cycles h g u k z := by
  have samePast : WalkRestart.past i.1 (PlanarExcursion.extend (WalkRestart.past i.1 w)) = WalkRestart.past i.1 w := by
    funext j; simp [WalkRestart.past,PlanarExcursion.extend,j.isLt]
  constructor
  · rintro ⟨a,b⟩
    have hit := (InwardReturn.label_iff.mp a).1.1
    exact ⟨a,stable h g same u protect k z i.1 (by rw [prefix_position z w le_rfl]; exact hit) samePast b⟩
  · rintro ⟨a,b⟩
    exact ⟨a,stable h g same u protect k z i.1 (InwardReturn.label_iff.mp a).1.1 samePast.symm b⟩

theorem mass (h g : Hop) (same : h.inner=g.inner) (u : ℝ) (protect : h.inner<u) (k : ℕ) (z : Site) (hz : h.inner≤length z) :
    (∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' label h g u k z i)) = μ (cycles h g u k z) := by
  have full := InwardReturn.mass_one (by linarith [h.positive] : 2<h.inner) z hz
  rw [←measure_iUnion (InwardReturn.disjoint h.inner z) (fun i => (Set.to_countable _).measurableSet.preimage (by unfold WalkRestart.past; fun_prop))] at full
  have ae : ∀ᵐ w ∂μ, w ∈ ⋃ i : ℕ × Site, WalkRestart.past i.1 ⁻¹' InwardReturn.label h.inner z i := by
    apply (prob_compl_eq_zero_iff _).mpr full
    exact MeasurableSet.iUnion fun i => (Set.to_countable _).measurableSet.preimage (by unfold WalkRestart.past; fun_prop)
  have dis : Pairwise (fun i j : ℕ × Site => Disjoint (WalkRestart.past i.1 ⁻¹' label h g u k z i) (WalkRestart.past j.1 ⁻¹' label h g u k z j)) :=
    fun i j ne => (InwardReturn.disjoint h.inner z ne).mono (fun _ v => v.1) (fun _ v => v.1)
  rw [←measure_iUnion dis (fun i => (Set.to_countable _).measurableSet.preimage (by unfold WalkRestart.past; fun_prop))]
  apply measure_congr; apply eventuallyEq_set.mpr
  filter_upwards [ae] with w hw
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hw
  constructor
  · intro a; obtain ⟨l,v⟩ := Set.mem_iUnion.mp a; exact ((marked_iff h g same u protect k z l w).mp v).2
  · exact fun v => Set.mem_iUnion.mpr ⟨i,(marked_iff h g same u protect k z i w).mpr ⟨hi,v⟩⟩

end
end CyclePrefix

namespace WideLocalClockScale
open Real Filter Set PlanarExcursion RadialMarks BranchScaling SuccessfulWalk
open RadiusCalibration OuterCollar ShortReturn
open scoped Topology
noncomputable section

def disc (j n : ℕ) := ((n:ℝ)+2)^64*outer j n
def nearR (j n : ℕ) := disc j n/2
def farR (j n : ℕ) := disc j n*(2+(log (disc j n))^3)
def firstP (j n : ℕ) := AnnulusAccuracy.ideal (smallR j n) (outer j n) (farR j n)
def laterP (j n : ℕ) := AnnulusAccuracy.ideal (smallR j n) (nearR j n) (farR j n)

lemma large (j n : ℕ) : 4 ≤ outer j n := (admissible n).trans (FactorialLadder.base_le (by linarith [admissible n]) _)
lemma disc_pos (j n : ℕ) : 0 < disc j n := by
  unfold disc; positivity [show 0<outer j n by linarith [large j n]]
lemma disc_lower (j n : ℕ) : ((n:ℝ)+2)*outer j n ≤ disc j n := by
  unfold disc
  apply mul_le_mul_of_nonneg_right _ (by linarith [large j n])
  simpa using pow_le_pow_right₀ (show (1:ℝ)≤n+2 by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by decide : 1≤64)

lemma disc_large (j n : ℕ) : 8 ≤ disc j n := by
  apply le_trans _ (disc_lower j n)
  nlinarith [large j n,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (show 0≤outer j n by linarith [large j n])]

lemma log_disc (j n : ℕ) : log (disc j n) = 64*L (n+2)+log (outer j n) := by
  rw [disc,log_mul (by positivity) (by linarith [large j n])]; simp [L,log_pow]

lemma logscale (j : ℕ) : Tendsto (fun n => log (disc j n)/deltaScale n) atTop (𝓝 3) := by
  have inv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have a := (((tendsto_const_nhds (x:=(64:ℝ))).mul (shift_log 2)).mul inv).add (outer_scale j)
  apply Tendsto.congr' _ (by simpa using a)
  filter_upwards with n
  rw [log_disc]
  change 64*(L (n+2)/L n)*(n:ℝ)⁻¹+log (outer j n)/deltaScale n=_
  unfold deltaScale; ring

lemma loglog (j : ℕ) : Tendsto (fun n => log (log (disc j n))/L n) atTop (𝓝 1) := by
  have il := tendsto_inv_atTop_zero.comp log_top
  have loglog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_top
  have raw := logscale j
  have t := (((continuousAt_log (by norm_num : (3:ℝ)≠0)).tendsto.comp raw).mul il).add (tendsto_const_nhds (x:=(1:ℝ)))
  apply Tendsto.congr' _ (by simpa using t.add loglog)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have np : 1 < (n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have lp : 0 < L n := log_pos np
  have dp := log_pos (show 1 < disc j n by linarith [disc_large j n])
  have d : 0 < deltaScale n := mul_pos (by linarith) lp
  change log (log (disc j n)/deltaScale n)*(L n)⁻¹+1+log (L n)/L n=_
  rw [log_div dp.ne' d.ne',deltaScale,log_mul (by linarith : (n:ℝ)≠0) lp.ne']
  unfold L at *; field_simp [lp.ne'] <;> ring

lemma first_gap (j : ℕ) : Tendsto (fun n => (log (outer j n)-log (smallR j n))/L n) atTop (𝓝 3) := by
  have raw := (tendsto_const_nhds (x:=(3:ℝ))).mul (shift_log (j+3))
  apply Tendsto.congr' _ (by simpa using raw)
  filter_upwards with n
  have gap := FactorialLadder.log_gap (show 0 < base n by linarith [admissible n]) (level j n+1)
  change log (outer j n)-log (smallR j n)=_ at gap
  rw [gap]
  change 3*(L (n+(j+3))/L n)=_
  unfold L level; push_cast; ring_nf

lemma middle_gap (j : ℕ) : Tendsto (fun n => (log (nearR j n)-log (smallR j n))/L n) atTop (𝓝 67) := by
  have il := tendsto_inv_atTop_zero.comp log_top
  have raw := (((tendsto_const_nhds (x:=(64:ℝ))).mul (shift_log 2)).add (first_gap j)).sub ((tendsto_const_nhds (x:=log 2)).mul il)
  apply Tendsto.congr' _ (by convert raw using 2 <;> norm_num)
  filter_upwards with n
  rw [nearR,log_div (disc_pos _ _).ne' (by norm_num),log_disc]
  change 64*(L (n+2)/L n)+_ - log 2*(L n)⁻¹=_
  ring

lemma top (j : ℕ) : Tendsto (fun n => log (disc j n)) atTop atTop := by
  apply tendsto_atTop_mono (f:=fun n => L (n+2)) _ (log_top.comp (tendsto_add_atTop_nat 2))
  intro n; rw [log_disc]
  linarith [show 0≤L (n+2) from log_nonneg (by exact_mod_cast (show 1≤n+2 by omega)),log_nonneg (show 1 ≤ outer j n by linarith [large j n])]

lemma numerator (j : ℕ) : Tendsto (fun n => log (2+log (disc j n)^3)/L n) atTop (𝓝 3) := by
  have l := (tendsto_const_nhds (x:=(3:ℝ))).mul (loglog j)
  have u := ((tendsto_const_nhds (x:=log 3)).mul (tendsto_inv_atTop_zero.comp log_top)).add l
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using l) (by simpa using u)
  · filter_upwards [(top j).eventually (eventually_ge_atTop 1),log_top.eventually (eventually_ge_atTop 1)] with n hx hn
    have p : 0 < log (disc j n)^3 := pow_pos (by linarith) _
    have lo := log_le_log p (show log (disc j n)^3 ≤ 2+log (disc j n)^3 by linarith)
    rw [log_pow] at lo
    change 3*(log (log (disc j n))/L n) ≤ _
    rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right (by simpa using lo) (by linarith)
  · filter_upwards [(top j).eventually (eventually_ge_atTop 1),log_top.eventually (eventually_ge_atTop 1)] with n hx hn
    have big := one_le_pow₀ hx (n:=3)
    have p : 0 < 2+log (disc j n)^3 := by linarith
    have hi := log_le_log p (show 2+log (disc j n)^3 ≤ 3*log (disc j n)^3 by linarith)
    rw [log_mul (by norm_num : (3:ℝ)≠0) (by linarith : log (disc j n)^3≠0),log_pow] at hi
    change _ ≤ log 3*(L n)⁻¹+3*(log (log (disc j n))/L n)
    rw [←div_eq_mul_inv,←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (by simpa using hi) (by linarith)

lemma denominator (j : ℕ) : Tendsto (fun n => (log (farR j n)-log (smallR j n))/L n) atTop (𝓝 70) := by
  have raw := ((first_gap j).add ((tendsto_const_nhds (x:=(64:ℝ))).mul (shift_log 2))).add (numerator j)
  apply Tendsto.congr' _ (by convert raw using 2 <;> norm_num)
  filter_upwards with n
  have p : 0 < log (disc j n) := log_pos (by linarith [disc_large j n])
  rw [farR,log_mul (disc_pos j n).ne' (by positivity),log_disc]
  ring

theorem chances (j : ℕ) : Tendsto (firstP j) atTop (𝓝 (3/70)) ∧ Tendsto (laterP j) atTop (𝓝 (67/70)) := by
  constructor
  · apply ((first_gap j).div (denominator j) (by norm_num)).congr'
    filter_upwards [log_top.eventually (eventually_gt_atTop 0)] with n p
    change (_/L n)/(_/L n)=_
    rw [div_div_div_cancel_right₀ p.ne']; rfl
  · apply ((middle_gap j).div (denominator j) (by norm_num)).congr'
    filter_upwards [log_top.eventually (eventually_gt_atTop 0)] with n p
    change (_/L n)/(_/L n)=_
    rw [div_div_div_cancel_right₀ p.ne']; rfl

end
end WideLocalClockScale

namespace WideLocalTrips
open Filter Set MeasureTheory Real PlanarExcursion RadialMarks LevelTrace AnnulusAccuracy
open FactorialLadder RadiusCalibration SuccessfulWalk BranchScaling OuterCollar ShortReturn WideLocalClockScale
open scoped Topology
noncomputable section

lemma geom (j n : ℕ) : outer j n ≤ nearR j n ∧ nearR j n+1 < farR j n := by
  have rp := large j n
  have np : 0 ≤ (n:ℝ) := by positivity
  have dp := disc_large j n
  have lp := log_pos (show 1 < disc j n by linarith)
  constructor
  · unfold nearR; nlinarith [disc_lower j n,mul_nonneg np (show 0≤outer j n by linarith)]
  · unfold nearR farR; nlinarith [mul_nonneg (disc_pos j n).le (pow_nonneg lp.le 3)]

def first (j n : ℕ) : Hop where
  inner := smallR j n
  middle := outer j n
  outer := farR j n
  inward := false
  positive := small_ge j n
  innerGap := (shortHop (admissible n) _ (collar j n)).innerGap
  outerGap := by linarith [(geom j n).1,(geom j n).2]

def again (j n : ℕ) : Hop where
  inner := smallR j n
  middle := nearR j n
  outer := farR j n
  inward := false
  positive := small_ge j n
  innerGap := (first j n).innerGap.trans_le (geom j n).1
  outerGap := (geom j n).2

def err (j n : ℕ) := error (smallR j n) (farR j n)

theorem vanishes (j : ℕ) : Tendsto (err j) atTop (𝓝 0) := by
  have den := denominator j
  have big := den.eventually (lt_mem_nhds (show (1:ℝ)<70 by norm_num))
  have il := tendsto_inv_atTop_zero.comp log_top
  have ub := (tendsto_const_nhds (x:=(2:ℝ))).mul il
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => (0:ℝ)) tendsto_const_nhds (by simpa using ub)
  · filter_upwards [big,log_top.eventually (eventually_gt_atTop 0)] with n h p
    have g := (lt_div_iff₀ p).mp h
    unfold err error
    positivity [show 0 < smallR j n by linarith [small_ge j n],show 0 < log (farR j n)-log (smallR j n) by linarith]
  · filter_upwards [big,log_top.eventually (eventually_gt_atTop 0)] with n h p
    have g := (lt_div_iff₀ p).mp h
    have pos : 0 < smallR j n := by linarith [small_ge j n]
    change 8/(smallR j n*(log (farR j n)-log (smallR j n))) ≤ 2*(L n)⁻¹
    rw [←div_div,←div_eq_mul_inv]
    exact div_le_div₀ (by positivity) ((div_le_iff₀ pos).mpr (by linarith [small_ge j n])) p (by linarith)

def event (j n k : ℕ) (z : Site) := CollarCycles.cycles (first j n) (again j n) (nearR j n) k z

end
end WideLocalTrips

namespace WideTripExpectation
open Set Filter Real MeasureTheory PlanarExcursion RadialMarks LevelTrace
open WideLocalClockScale OuterCollar RadiusCalibration
open PointHitting (length)
open scoped Topology
noncomputable section

def label (j n k : ℕ) (z : Site) := CyclePrefix.label (WideLocalTrips.first j n) (WideLocalTrips.again j n) (nearR j n) (k+1) z

theorem mass (j n k : ℕ) (z : Site) (hz : shell (outer j n) z) :
    (∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' label j n k z i)) = μ (WideLocalTrips.event j n (k+1) z) := by
  have g := (WideLocalTrips.first j n).innerGap
  change smallR j n+1 < outer j n at g
  exact CyclePrefix.mass (WideLocalTrips.first j n) (WideLocalTrips.again j n) rfl (nearR j n) (by change smallR j n<nearR j n; linarith [(WideLocalTrips.geom j n).1]) (k+1) z
    (by change smallR j n ≤ length z; linarith [hz.1])

theorem limit : Tendsto (fun K : ℕ => 1-(67/70:ℝ)^K) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤67/70) (by norm_num : (67/70:ℝ)<1))

end
end WideTripExpectation

namespace WideMarkedReal
open Set MeasureTheory PlanarExcursion RadialMarks LadderRoutes ReflectedLevels ReflectedWords MarkedWord
open SuccessfulWalk RadiusCalibration OuterCollar
open scoped ENNReal Topology
noncomputable section

theorem bounds {B : ℝ} {hB : 4≤B} {cap : ℕ} (T : Test hB cap) (e : err B ≤ 1)
    (p q : ℝ) (pp : 0≤p) (pq : 0≤q) (test : ∀ z, shell (start B cap) z →
      ENNReal.ofReal p ≤ ∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' T.label z i) ∧
      (∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' T.label z i)) ≤ ENNReal.ofReal q)
    (j : ℕ) (bs : List Bool) (J : ℕ → Bool) (ok : safe j bs) (v : allowed cap j bs J) (z : Site) (hz : shell (start B j) z) :
    let Q := product (idealW hB cap) j bs
    let δ := (bs.length:ℝ)*err B
    p^(num J bs.length)*(1-δ)*Q ≤ μ.real (MarkedWord.event T j bs J z) ∧
      μ.real (MarkedWord.event T j bs J z) ≤ q^(num J bs.length)*Real.exp δ*Q := by
  have ⟨l,u⟩ := MarkedWord.bounds T e (ENNReal.ofReal p) (ENNReal.ofReal q) test j bs J ok v z hz
  have low := ENNReal.toReal_mono (measure_ne_top _ _) l
  have high := ENNReal.toReal_mono (by finiteness) u
  have ps := product_nonneg _ (ideal_nonneg hB cap) j bs
  have er := err_nonneg hB
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal pp,ENNReal.toReal_ofReal pq,ENNReal.toReal_ofReal ps,
    ENNReal.toReal_ofReal (sub_nonneg.mpr e),ENNReal.toReal_ofReal (by linarith : 0≤1+err B)] at low high
  have bern := one_add_mul_le_pow (a:= -(err B)) (by linarith) bs.length
  have lo : 1-(bs.length:ℝ)*err B ≤ (1-err B)^bs.length := by simpa [sub_eq_add_neg] using bern
  have hi : (1+err B)^bs.length ≤ Real.exp ((bs.length:ℝ)*err B) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (err B)]) _
  exact ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lo (pow_nonneg pp _)) ps).trans low,
    high.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (pow_nonneg pq _)) ps)⟩

def program (j n k : ℕ) : Test (admissible n) (level j n) where
  label := WideTripExpectation.label j n k
  sub := by intro z i a h; simp only [ReflectedLevels.record,if_true]; exact h.1

end
end WideMarkedReal

namespace WideTripRates
open Filter Real Set MeasureTheory PlanarExcursion RadialMarks SuccessfulWalk WindowLaw
open WideLocalClockScale OuterCollar RadiusCalibration
open scoped ENNReal Topology
noncomputable section

def rate (k : ℕ) := (3/70:ℝ)*(67/70)^k
def low (j k n : ℕ) := (firstP j n-WideLocalTrips.err j n)*(laterP j n-WideLocalTrips.err j n)^k
def high (j k n : ℕ) := (firstP j n+WideLocalTrips.err j n)*(laterP j n+WideLocalTrips.err j n)^k

lemma limits (j k : ℕ) : Tendsto (low j k) atTop (𝓝 (rate k)) ∧ Tendsto (high j k) atTop (𝓝 (rate k)) := by
  obtain ⟨a,b⟩ := chances j
  have t := WideLocalTrips.vanishes j
  unfold low high rate
  exact ⟨by simpa using (a.sub t).mul ((b.sub t).pow k),
    by simpa using (a.add t).mul ((b.add t).pow k)⟩

lemma estimates (j k : ℕ) :
    ∀ᶠ n in atTop, 0≤low j k n ∧ 0≤high j k n ∧ ∀ z, shell (outer j n) z →
      ENNReal.ofReal (low j k n) ≤ ∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' (WideMarkedReal.program j n k).label z i) ∧
      (∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' (WideMarkedReal.program j n k).label z i)) ≤ ENNReal.ofReal (high j k n) := by
  have a := (chances j).1
  have b := (chances j).2
  have t := WideLocalTrips.vanishes j
  have bp := (b.sub t).eventually (lt_mem_nhds (by norm_num : 0 < (67/70:ℝ)-0))
  have ap := (a.sub t).eventually (lt_mem_nhds (by norm_num : 0 < (3/70:ℝ)-0))
  have bq := (b.add t).eventually (lt_mem_nhds (by norm_num : 0 < (67/70:ℝ)+0))
  have br : 0 < rate k := by unfold rate; positivity
  have ⟨l,r⟩ := limits j k
  filter_upwards [ap,bp,bq,l.eventually (lt_mem_nhds br),r.eventually (lt_mem_nhds br)] with n ap bp bq l r
  refine ⟨l.le,r.le,?_⟩
  intro z hz
  have c (h : LevelTrace.Hop) (y : Site) (hy : shell h.middle y) :
      AnnulusAccuracy.ideal h.inner h.middle h.outer - AnnulusAccuracy.error h.inner h.outer ≤ CollarCycles.law h y ∧
      CollarCycles.law h y ≤ AnnulusAccuracy.ideal h.inner h.middle h.outer + AnnulusAccuracy.error h.inner h.outer := by
    have u := abs_le.mp (AnnulusAccuracy.accuracy (R:=h.outer) (s:=h.middle) h.positive (by linarith [h.innerGap]) (by linarith [h.outerGap]) hy)
    unfold CollarCycles.law; constructor <;> linarith [u.1,u.2]
  have bounds : low j k n ≤ μ.real (WideLocalTrips.event j n (k+1) z) ∧ μ.real (WideLocalTrips.event j n (k+1) z) ≤ high j k n := by
    apply CollarCycles.bounds (WideLocalTrips.first j n) (WideLocalTrips.again j n) rfl rfl (by change 2<nearR j n; linarith [(WideLocalTrips.geom j n).1,large j n]) (WideLocalTrips.geom j n).2.le k ap.le bp.le bq.le
    · exact c _
    · exact hz
    · exact c (WideLocalTrips.first j n) z hz
  change ENNReal.ofReal _ ≤ ∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' WideTripExpectation.label j n k z i) ∧ (∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' WideTripExpectation.label j n k z i)) ≤ ENNReal.ofReal _
  rw [WideTripExpectation.mass _ _ _ _ hz]
  constructor
  · simpa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal bounds.1
  · simpa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal bounds.2

lemma roots_top {ζ : ℝ} (hp : 0<ζ) (a : ℕ → ℕ) (hw : ∀ᶠ n in atTop, near ζ (n+1) (a n)) :
    Tendsto (fun n => (a n:ℝ)) atTop atTop := by
  have big := ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).atTop_mul_atTop₀ BranchScaling.log_top
  have rat := QuotaCount.root_scale hp a hw
  have bound := rat.eventually (lt_mem_nhds (show ζ/2<ζ by linarith))
  apply tendsto_atTop_mono' _ _ (big.const_mul_atTop (show 0<ζ/2 by linarith))
  filter_upwards [bound,BranchScaling.log_top.eventually (eventually_gt_atTop 0),eventually_ge_atTop 1] with n r p nn
  have sp : 0<BranchScaling.scale n := by unfold BranchScaling.scale; positivity [show 0<(n:ℝ) by exact_mod_cast (show 0<n by omega)]
  exact ((lt_div_iff₀ sp).mp r).le

end
end WideTripRates

namespace MarkedRoots
open Set MeasureTheory PlanarExcursion RadialMarks LadderRoutes ReflectedLevels ReflectedWords
open RadialForests ForestConcatenation ManyExcursions OuterPassages MarkedWord
noncomputable section

def mark (t i : ℕ) := decide (i=t)
def join (J K : ℕ → Bool) := fun i => J i || K i

lemma empty_num (k : ℕ) : num (fun _ => false) k=0 := by induction k with
  | zero => rfl
  | succ k ih => rw [num_succ]; simp only [Bool.false_eq_true,if_false,zero_add]; exact ih

lemma mark_num (t k : ℕ) : num (mark t) k=if t<k then 1 else 0 := by
  induction k generalizing t with
  | zero => simp [num]
  | succ k ih =>
    rw [num_succ]
    cases t with
    | zero =>
      have eq : tail (mark 0)=(fun _ => false) := by funext i; simp [tail,mark]
      rw [eq,empty_num]; simp [mark]
    | succ t =>
      have eq : tail (mark (t+1))=mark t := by funext i; simp [tail,mark]
      rw [eq,ih]; simp [mark]

lemma join_num (J K : ℕ → Bool) (dis : ∀ i, J i=true → K i=false) (n : ℕ) :
    num (join J K) n=num J n+num K n := by
  induction n generalizing J K with
  | zero => rfl
  | succ n ih =>
    rw [num_succ,num_succ J,num_succ K]
    change (if J 0 || K 0 then 1 else 0)+num (join (tail J) (tail K)) n=_
    rw [ih (tail J) (tail K) (fun i => dis (i+1))]
    cases a : J 0 <;> cases b : K 0 <;> simp_all [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]

lemma allow {cap j : ℕ} (bs : List Bool) (J : ℕ → Bool)
    (h : ∀ i<bs.length, J i=true → finish j (bs.take i)=cap ∧ bs[i]?=some true) : allowed cap j bs J := by
  induction bs generalizing j J with
  | nil => trivial
  | cons b bs ih =>
    exact ⟨fun v => by simpa [finish] using h 0 (by simp) v,ih (tail J) (j:=move j b) (fun i hi v => by simpa [tail,finish] using h (i+1) (by simpa using hi) v)⟩

lemma mono {B : ℝ} {hB : 4≤B} {cap : ℕ} (P : Test hB cap) (j : ℕ) (bs : List Bool) (J : ℕ → Bool)
    (ok : allowed cap j bs J) (z : Site) : MarkedWord.event P j bs J z ⊆ ReflectedWords.event hB cap j bs z := by
  induction bs generalizing j J z with
  | nil => exact Set.Subset.rfl
  | cons b bs ih =>
    intro w hw
    obtain ⟨i,p,q⟩ := Set.mem_iUnion.mp hw
    exact Set.mem_iUnion.mpr ⟨i,step_subset P j b _ ok.1 z i p,ih _ _ ok.2 _ q⟩

lemma one {cs : List ℕ} (j : ℕ) (f : List (Tree cs)) (i : ℕ) (hi : i<f.length) :
    allowed (cap j cs) (cap j cs) (bits cs f) (mark (boundary f i)) ∧ num (mark (boundary f i)) (bits cs f).length=1 := by
  have d := (next j cs f i hi).1
  have l := (atBoundary j cs f (i+1)).1
  refine ⟨allow _ _ ?_,by rw [mark_num,if_pos (by omega)]⟩
  intro k _ yes
  obtain rfl : k=boundary f i := by simpa [mark] using yes
  exact ⟨(atBoundary j cs f i).2,ScreenedPassages.firstBit f i hi⟩

lemma two {cs : List ℕ} (j : ℕ) (f : List (Tree cs)) (i k : ℕ) (hi : i<f.length) (hk : k<f.length) (ne : i≠k) :
    allowed (cap j cs) (cap j cs) (bits cs f) (join (mark (boundary f i)) (mark (boundary f k))) ∧
    num (join (mark (boundary f i)) (mark (boundary f k))) (bits cs f).length=2 := by
  have increasingB (i k : ℕ) (h : i<k) (d : k≤f.length) : boundary f i < boundary f k :=
    increasing _ (fun q hq => by have w := (next j cs f q hq).1; omega) h d
  have diff : boundary f i ≠ boundary f k := by
    rcases lt_or_gt_of_ne ne with a|a
    · exact (increasingB _ _ a hk.le).ne
    · exact (increasingB _ _ a hi.le).ne'
  constructor
  · apply allow; intro t _ eq
    have either : t=boundary f i ∨ t=boundary f k := by simpa [join,mark] using eq
    rcases either with rfl|rfl
    · exact ⟨(atBoundary j cs f i).2,ScreenedPassages.firstBit f i hi⟩
    · exact ⟨(atBoundary j cs f k).2,ScreenedPassages.firstBit f k hk⟩
  · have dis (t : ℕ) (yes : mark (boundary f i) t=true) : mark (boundary f k) t=false := by
      have eq : t=boundary f i := by simpa [mark] using yes
      simp [mark,eq,diff]
    rw [join_num _ _ dis,
        (one j f i hi).2,(one j f k hk).2]

end
end MarkedRoots

namespace ConditionalTally
open MeasureTheory Set Filter
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def tally (m : ℕ) (A : ℕ → Set Ω) (w : Ω) : ℝ := ∑ i ∈ Finset.range m, (A i).indicator (1 : Ω → ℝ) w

theorem penalty (m : ℕ) (hm : 0< m) (E : Set Ω) (A : ℕ → Set Ω) (me : MeasurableSet E)
    (ma : ∀ i< m, MeasurableSet (A i)) (sub : ∀ i< m, A i ⊆ E)
    {b p q u v ε : ℝ} (bp : 0≤b) (vp : 0≤v) (ep : 0<ε)
    (total : μ.real E ≤ u) (single : ∀ i< m, p ≤ μ.real (A i) ∧ μ.real (A i) ≤ q)
    (pair : ∀ i< m, ∀ j< m, i≠j → μ.real (A i ∩ A j) ≤ v) :
    ε^2 * μ.real {w | w∈E ∧ tally m A w/(m:ℝ) ≤ b-ε} ≤ q/(m:ℝ)+v-2*b*p+b^2*u := by
  classical
  let I := Finset.range m
  let f := fun i => (A i).indicator (1 : Ω → ℝ)
  let g := E.indicator (1 : Ω → ℝ)
  let T := tally m A
  let γ (w : Ω) := T w/(m:ℝ)-b*g w
  let bad := {w | w∈E ∧ T w/(m:ℝ) ≤ b-ε}
  have mp : (0:ℝ)< m := by exact_mod_cast hm
  have fid (i) (h : i∈I) : Integrable (f i) μ := (integrable_const _).indicator (ma i (Finset.mem_range.mp h))
  have ti : Integrable T μ := integrable_finsetSum I fid
  have gi : Integrable g μ := (integrable_const _).indicator me
  have gmean : ∫ w, g w ∂μ = μ.real E := integral_indicator_one me
  have tiMean : (m:ℝ)*p ≤ ∫ w, T w ∂μ := by
    change _ ≤ ∫ w, ∑ i ∈ I, f i w ∂μ
    rw [integral_finsetSum I fid]
    have lb := Finset.sum_le_sum (s:=I) (fun i h =>
      ((single i (Finset.mem_range.mp h)).1.trans_eq (integral_indicator_one (ma i (Finset.mem_range.mp h))).symm))
    simpa [I,f] using lb
  have products (i j : ℕ) (w : Ω) :
      f i w*f j w = (A i ∩ A j).indicator (1 : Ω → ℝ) w := by
    by_cases x : w∈A i <;> by_cases y : w∈A j <;> simp [f,x,y]
  have prodMeas (i j) (hi : i∈I) (hj : j∈I) : MeasurableSet (A i ∩ A j) :=
    (ma i (Finset.mem_range.mp hi)).inter (ma j (Finset.mem_range.mp hj))
  have prodInt (i j) (hi : i∈I) (hj : j∈I) : Integrable ((A i ∩ A j).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const _).indicator (prodMeas i j hi hj)
  have square (w) : T w^2 = ∑ i ∈ I, ∑ j ∈ I, (A i ∩ A j).indicator (1 : Ω → ℝ) w := by
    change (∑ i ∈ I, f i w)^2=_
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum,products]
    exact Finset.sum_comm
  have ts : Integrable (fun w => T w^2) μ := by
    simp only [square]
    exact integrable_finsetSum I (fun i hi => integrable_finsetSum I (fun j hj => prodInt i j hi hj))
  have tsMean : (∫ w, T w^2 ∂μ) ≤ (m:ℝ)*q+(m:ℝ)^2*v := by
    simp only [square]
    rw [integral_finsetSum I (fun i hi => integrable_finsetSum I (fun j hj => prodInt i j hi hj))]
    have row (i) (hi : i∈I) : (∫ w, ∑ j ∈ I, (A i ∩ A j).indicator (1 : Ω → ℝ) w ∂μ) ≤ q+(m:ℝ)*v := by
      rw [integral_finsetSum I (fun j hj => prodInt i j hi hj)]
      have cmp : ∀ j∈I, μ.real (A i ∩ A j) ≤ (if j=i then q else 0)+v := by
        intro j hj; by_cases eq : j=i
        · subst j; simp only [inter_self,if_true]; linarith [(single i (Finset.mem_range.mp hi)).2]
        · simp only [if_neg eq,zero_add]; exact pair i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) (Ne.symm eq)
      have r := Finset.sum_le_sum (s:=I) (fun j hj => (integral_indicator_one (prodMeas _ _ hi hj)).le.trans (cmp j hj))
      simpa [Finset.sum_add_distrib,I,Finset.mem_range.mp hi] using r
    have t := Finset.sum_le_sum row
    apply t.trans_eq
    simp [I]; ring
  have tg (w) : T w*g w=T w := by
    by_cases h : w∈E
    · simp [g,h]
    · have hv : T w=0 := Finset.sum_eq_zero (fun i hi => by have n : w∉A i := fun v => h (sub i (Finset.mem_range.mp hi) v); simp [n])
      rw [hv,zero_mul]
  have gg (w) : g w^2=g w := by by_cases h : w∈E <;> simp [g,h]
  have identity (w) : γ w^2=T w^2/(m:ℝ)^2-(2*b/(m:ℝ))*T w+b^2*g w := by
    dsimp [γ]
    calc
      _ = T w^2/(m:ℝ)^2 - (2*b/(m:ℝ))*(T w*g w) + b^2*g w^2 := by ring
      _ = _ := by rw [tg,gg]
  have leftInt := ts.div_const ((m:ℝ)^2)
  have midInt := ti.const_mul (2*b/(m:ℝ))
  have rightInt := gi.const_mul (b^2)
  have mi : Measurable T := Finset.measurable_fun_sum I fun i hi => measurable_const.indicator (ma i (Finset.mem_range.mp hi))
  have mb : MeasurableSet bad := me.inter (measurableSet_le (mi.div_const _) measurable_const)
  have bound : ∀ w, bad.indicator (fun _ => ε^2) w ≤ γ w^2 := by
    intro w; by_cases h : w∈bad
    · obtain ⟨inE,less⟩ := (show w∈E ∧ _ from h)
      rw [Set.indicator_of_mem h]; simp only [γ,g,Set.indicator_of_mem inE,Pi.one_apply,mul_one]
      change T w/(m:ℝ) ≤ b-ε at less
      nlinarith [mul_nonneg (show 0≤b-T w/(m:ℝ)-ε by linarith) (show 0≤b-T w/(m:ℝ)+ε by linarith)]
    · rw [Set.indicator_of_notMem h]; exact sq_nonneg _
  have int := integral_mono ((integrable_const _).indicator mb)
    (show Integrable (fun w => γ w^2) μ by simp only [identity]; exact (leftInt.sub midInt).add rightInt) bound
  simp only [identity] at int
  have subtraction : Integrable (fun w => T w^2/(m:ℝ)^2- (2*b/(m:ℝ))*T w) μ := leftInt.sub midInt
  rw [integral_indicator_const _ mb,integral_add subtraction rightInt,integral_sub leftInt midInt,
    integral_div,integral_const_mul,integral_const_mul,gmean] at int
  have L := mul_le_mul_of_nonneg_left tiMean (show 0 ≤ 2*b/(m:ℝ) by positivity)
  have U := mul_le_mul_of_nonneg_left total (sq_nonneg b)
  have R := div_le_div_of_nonneg_right tsMean (sq_nonneg (m:ℝ))
  have eq : ((m:ℝ)*q+(m:ℝ)^2*v)/(m:ℝ)^2=q/(m:ℝ)+v := by field_simp [mp.ne'] <;> ring
  rw [eq] at R
  have eq' : 2*b/(m:ℝ)*((m:ℝ)*p)=2*b*p := by field_simp [mp.ne']
  rw [eq'] at L
  change ε^2*μ.real bad ≤ _
  change μ.real bad • ε^2 ≤ _ at int
  simp only [smul_eq_mul] at int
  linarith

end
end ConditionalTally

namespace WideForestPenalty
open Set MeasureTheory Real PlanarExcursion RadialMarks FactorialLadder LadderRoutes
open ReflectedLevels ReflectedWords RadialForests ForestConcatenation ManyExcursions OuterPassages
open MarkedWord MarkedRoots
open scoped ENNReal
noncomputable section

def rootEvent {B : ℝ} {hB : 4≤B} {s : ℕ} (T : Test hB s) {cs : List ℕ} (f : List (Tree cs)) (z : Site) (i : ℕ) :=
  MarkedWord.event T s (bits cs f) (mark (boundary f i)) z

def bad {B : ℝ} {hB : 4≤B} {s : ℕ} (T : Test hB s) {cs : List ℕ} (f : List (Tree cs)) (m : ℕ) (b ε : ℝ) (z : Site) : Set Path :=
  {w | w∈ReflectedWords.event hB s s (bits cs f) z ∧ ConditionalTally.tally m (rootEvent T f z) w/(m:ℝ) ≤ b-ε}

def cost (m : ℕ) (p q b d : ℝ) := q*exp d/(m:ℝ)+q^2*exp d-2*b*p*(1-d)+b^2*exp d

theorem bound {B : ℝ} (hB : 4≤B) (j : ℕ) (cs : List ℕ) (m : ℕ) (hm : 0 < m) (T : Test hB (cap j cs))
    (p q b ε d : ℝ) (pp : 0≤p) (pq : 0≤q) (bp : 0≤b) (ep : 0<ε)
    (test : ∀ z, shell (start B (cap j cs)) z →
      ENNReal.ofReal p ≤ ∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' T.label z i) ∧
      (∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' T.label z i)) ≤ ENNReal.ofReal q)
    (f : List (Tree cs)) (hf : f∈forests cs m) (z : Site) (hz : shell (start B (cap j cs)) z)
    (dd : ((bits cs f).length:ℝ)*err B≤d) :
    let s := cap j cs
    let W := product (idealW hB s) s (bits cs f)
    ε^2*μ.real (bad T f m b ε z) ≤ cost m p q b d*W := by
  let s := cap j cs
  let bs := bits cs f
  let W := product (idealW hB s) s bs
  let E := ReflectedWords.event hB s s bs z
  let A := rootEvent T f z
  have safe := (forest_eval hB j cs m f hf).allowed
  have num := roots hf
  have posW : 0≤W := product_nonneg _ (ideal_nonneg _ _) _ _
  have e := err_le_one hB
  have pred := WideMarkedReal.bounds T e p q pp pq test s bs
  have cmp1 := sub_le_sub_left dd 1
  have cmp2 := exp_le_exp.mpr dd
  have single (i : ℕ) (hi : i< m) : p*(1-d)*W ≤ μ.real (A i) ∧ μ.real (A i) ≤ q*exp d*W := by
    obtain ⟨v,nm⟩ := one j f i (by omega)
    have val := pred (mark (boundary f i)) safe v z hz
    dsimp only at val; simp only [bs,nm,pow_one] at val
    exact ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cmp1 pp) posW).trans val.1,
      val.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cmp2 pq) posW)⟩
  have pair (i k : ℕ) (hi : i< m) (hk : k< m) (neq : i≠k) : μ.real (A i ∩ A k) ≤ q^2*exp d*W := by
    have h1 := (one j f i (by omega)).1
    have h2 := (one j f k (by omega)).1
    obtain ⟨v,nm⟩ := two j f i k (by omega) (by omega) neq
    change μ.real (MarkedWord.event T s bs _ z ∩ MarkedWord.event T s bs _ z) ≤ _
    rw [intersection T s bs _ _ h1 h2 z]
    have val := (pred (join (mark (boundary f i)) (mark (boundary f k))) safe v z hz).2
    simp only [bs,nm] at val
    exact val.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cmp2 (sq_nonneg q)) posW)
  have upper : μ.real E ≤ exp d*W := (ReflectedWords.bounds hB e s s bs safe z hz).2.trans (mul_le_mul_of_nonneg_right cmp2 posW)
  have r := ConditionalTally.penalty μ m hm E A (measurable_event _ _ _ _ _)
    (fun i _ => MarkedWord.measurable _ _ _ _ _) (fun i hi => MarkedRoots.mono T s bs _ (one j f i (by omega)).1 z)
    bp (show 0≤q^2*exp d*W by positivity) ep upper single (fun i hi k hk ne => pair i k hi hk ne)
  apply r.trans_eq
  unfold cost; ring

end
end WideForestPenalty

namespace WideProfilePenalty
open Set MeasureTheory Real PlanarExcursion RadialMarks FactorialLadder LadderRoutes
open ReflectedLevels ReflectedWords RadialForests ForestConcatenation ManyExcursions
open WindowProfiles WideForestPenalty MarkedWord
open scoped ENNReal
noncomputable section

def missed {B : ℝ} {hB : 4≤B} {s : ℕ} (T : Test hB s) (m : ℕ) (b ε : ℝ) (cs : List ℕ) (z : Site) :=
  ⋃ f ∈ forests cs m, WideForestPenalty.bad T f m b ε z

def excluded {B : ℝ} {hB : 4≤B} (ζ : ℝ) (j n m : ℕ) (T : Test hB (j+n+1)) (b ε : ℝ) (z : Site) :=
  ⋃ cs ∈ families ζ n, missed T m b ε cs z

private lemma profile {B : ℝ} (hB : 4≤B) (j s m : ℕ) (hm : 0 < m) (cs : List ℕ) (eq : cap j cs=s)
    (T : Test hB s) (p q b ε d : ℝ) (pp : 0≤p) (pq : 0≤q) (bp : 0≤b) (ep : 0<ε) (test : ∀ z, shell (start B s) z →
      ENNReal.ofReal p ≤ ∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' T.label z i) ∧
      (∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' T.label z i)) ≤ ENNReal.ofReal q)
    (dd : ((2*(m+cs.sum):ℕ):ℝ)*err B≤d) (z : Site) (hz : shell (start B s) z) :
    μ.real (missed T m b ε cs z) ≤ cost m p q b d / ε^2*BranchLaw.law j cs m := by
  subst s
  let s := cap j cs
  let val := idealW hB s
  let M := ForestMass.predicted (fun i => val (j+i) false) (fun i => val (j+i) true) cs m
  let C := cost m p q b d / ε^2
  have each (f) (hf : f ∈ forests cs m) : μ.real (WideForestPenalty.bad T f m b ε z) ≤ C*M := by
    have raw := WideForestPenalty.bound hB j cs m hm T p q b ε d pp pq bp ep test f hf z hz (by simpa only [bits_length cs m f hf] using dd)
    have h := (forest_eval hB j cs m f hf).mass
    have up : ε^2*μ.real (WideForestPenalty.bad T f m b ε z) ≤ cost m p q b d*M := by simpa only [h,M,val,s] using raw
    have e := (le_div_iff₀ (sq_pos_of_pos ep)).mpr (by rwa [mul_comm] : μ.real (WideForestPenalty.bad T f m b ε z)*ε^2 ≤ cost m p q b d*M)
    apply e.trans_eq; unfold C; ring
  have all := (measureReal_biUnion_finset_le (μ:=μ) (forests cs m) (fun f => WideForestPenalty.bad T f m b ε z)).trans (Finset.sum_le_sum each)
  rw [← BranchLaw.probability_eq hB j cs m]
  simpa [missed,probability,C,M,val,s,forest_count,mul_assoc,mul_comm,mul_left_comm] using all

theorem upper {B : ℝ} (hB : 4≤B) (ζ : ℝ) (j n m : ℕ) (hm : 0 < m) (T : Test hB (j+n+1))
    (p q b ε : ℝ) (pp : 0≤p) (pq : 0≤q) (bp : 0≤b) (ep : 0<ε) (test : ∀ z, shell (start B (j+n+1)) z →
      ENNReal.ofReal p ≤ ∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' T.label z i) ∧
      (∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' T.label z i)) ≤ ENNReal.ofReal q)
    (z : Site) (hz : shell (start B (j+n+1)) z) :
    let d := ((2*(m+budget ζ n):ℕ):ℝ)*err B
    μ.real (excluded ζ j n m T b ε z) ≤ cost m p q b d / ε^2*success ζ j n m := by
  let d := ((2*(m+budget ζ n):ℕ):ℝ)*err B
  have each (cs) (hc : cs ∈ families ζ n) : μ.real (missed T m b ε cs z) ≤ cost m p q b d/ε^2*BranchLaw.law j cs m := by
    apply profile hB j _ m hm cs (by rw [cap,(shape hc).1]) T p q b ε d pp pq bp ep test _ z hz
    apply mul_le_mul_of_nonneg_right _ (err_nonneg hB)
    exact_mod_cast (show 2*(m+cs.sum) ≤ 2*(m+budget ζ n) by linarith [(shape hc).2])
  have r := (measureReal_biUnion_finset_le (μ:=μ) (families ζ n) (fun cs => missed T m b ε cs z)).trans (Finset.sum_le_sum each)
  rw [←Finset.mul_sum,sum_law] at r
  exact r

end
end WideProfilePenalty

namespace WideWindowClock
open Filter Real Set MeasureTheory PlanarExcursion RadialMarks LevelTrace
open SuccessfulWalk WindowLaw WindowProfiles RadiusCalibration WideTripRates
open scoped Topology
noncomputable section

def loss (ζ ε : ℝ) (j n m k : ℕ) (z : Site) :=
  WideProfilePenalty.excluded ζ j n m (WideMarkedReal.program j n k) (rate k) ε z

def event (ζ ε : ℝ) (j n m K : ℕ) (z : Site) :=
  WindowProfiles.event (admissible n) ζ j n m z \ ⋃ k ∈ Finset.range K, loss ζ ε j n m k z

theorem relative_loss {ζ ε : ℝ} (hp : 0<ζ) (ep : 0<ε) (j k : ℕ) (a : ℕ → ℕ)
    (hw : ∀ᶠ n in atTop, near ζ (n+1) (a n)) (z : ℕ → Site) (hz : ∀ n, shell (outer j n) (z n)) :
    Tendsto (fun n => μ.real (loss ζ ε j n (a n) k (z n))/success ζ j n (a n)) atTop (𝓝 0) := by
  let d (n : ℕ) := ((2*(a n+budget ζ n):ℕ):ℝ)*ReflectedLevels.err (base n)
  have dt : Tendsto d atTop (𝓝 0) := SuccessfulWalk.small hp a hw
  have et : Tendsto (fun n => exp (d n)) atTop (𝓝 1) := by simpa [Function.comp_def] using (continuous_exp.continuousAt.tendsto.comp dt)
  have it := tendsto_inv_atTop_zero.comp (roots_top hp a hw)
  obtain ⟨lo,hi⟩ := limits j k
  let b := rate k
  have raw := ((((hi.mul et).mul it).add ((hi.pow 2).mul et)).sub (((tendsto_const_nhds (x:=2*b)).mul lo).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub dt))).add ((tendsto_const_nhds (x:=b^2)).mul et)
  have c : Tendsto (fun n => WideForestPenalty.cost (a n) (WideTripRates.low j k n) (WideTripRates.high j k n) b (d n)/ε^2) atTop (𝓝 0) := by
    have eq : rate k*1*0+(rate k)^2*1-2*b*(rate k)*(1-0)+b^2*1 = 0 := by dsimp [b]; ring
    simpa only [WideForestPenalty.cost,div_eq_mul_inv,Function.comp_apply,eq,zero_mul] using raw.div_const (ε^2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => (0:ℝ)) tendsto_const_nhds c
  · exact Eventually.of_forall fun n => div_nonneg measureReal_nonneg (SuccessfulChain.nonneg _ _ _ _)
  · have pp := (tendsto_add_atTop_nat 1).eventually (WindowSum.parent_pos hp)
    filter_upwards [hw,pp,estimates j k] with n w p ⟨lp,uq,test⟩
    have positive := p _ w
    apply (div_le_iff₀ (SuccessfulChain.pos hp _ _ _ positive)).mpr
    exact WideProfilePenalty.upper (admissible n) ζ j n (a n) positive _ _ _ b ε lp uq (by unfold b rate; positivity) ep test _ (hz n)

theorem relative {ζ ε : ℝ} (hp : 0<ζ) (ep : 0<ε) (j K : ℕ) (a : ℕ → ℕ)
    (hw : ∀ᶠ n in atTop, near ζ (n+1) (a n)) (z : ℕ → Site) (hz : ∀ n, shell (outer j n) (z n)) :
    Tendsto (fun n => μ.real (event ζ ε j n (a n) K (z n))/success ζ j n (a n)) atTop (𝓝 1) := by
  let H (n : ℕ) := success ζ j n (a n)
  let P (n : ℕ) := WindowProfiles.event (admissible n) ζ j n (a n) (z n)
  let X (n k : ℕ) := loss ζ ε j n (a n) k (z n)
  have r := SuccessfulWalk.ratio hp j a hw z hz
  have small : Tendsto (fun n => ∑ k ∈ Finset.range K, μ.real (X n k)/H n) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range K) (fun k _ => relative_loss hp ep j k a hw z hz)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using r.sub small) r
  · filter_upwards with n
    change μ.real (P n)/H n - (∑ k ∈ Finset.range K, μ.real (X n k)/H n) ≤ _
    rw [←Finset.sum_div,←sub_div]
    apply div_le_div_of_nonneg_right _ (SuccessfulChain.nonneg _ _ _ _)
    exact (sub_le_sub_left (measureReal_biUnion_finset_le (μ:=μ) (Finset.range K) (X n)) _).trans (le_measureReal_sdiff (μ:=μ) (s₁:=P n) (s₂:=⋃ k ∈ Finset.range K, X n k) (measure_ne_top _ _))
  · exact Eventually.of_forall fun n => div_le_div_of_nonneg_right (measureReal_mono Set.sdiff_subset) (SuccessfulChain.nonneg _ _ _ _)

end
end WideWindowClock

namespace ObservedReturns
open MeasureTheory Set PlanarExcursion RadialMarks LevelTrace TraceComparison
open FactorialLadder LadderRoutes ReflectedLevels ReflectedWords RadialForests ForestWords ManyExcursions ManyAvoidance
open PointHitting (length)
noncomputable section

theorem exists_times {B : ℝ} (hB : 4 ≤ B) (cap j : ℕ) (bs : List Bool) (ok : safe j bs)
    (z : Site) (hz : shell (start B j) z) {w : Path} (hw : w ∈ ReflectedWords.event hB cap j bs z) :
    ∃ t : ℕ → ℕ, t 0 = 0 ∧ (∀ i < bs.length, t i < t (i+1)) ∧
      (∀ i ≤ bs.length, shell (start B (finish j (bs.take i))) (S z (t i) w)) ∧
      (∀ i ≤ t bs.length, B-1 ≤ length (S z i w)) ∧
      ∀ (P : MarkedWord.Test hB cap) (J : ℕ → Bool), MarkedWord.allowed cap j bs J → w ∈ MarkedWord.event P j bs J z →
        ∀ i < bs.length, J i=true →
          WalkRestart.past (t (i+1)-t i) (WalkRestart.future (t i) w) ∈
            P.label (S z (t i) w) (t (i+1)-t i,S z (t (i+1)) w) := by
  induction bs generalizing j z w with
  | nil =>
    have eq : S z 0 w=z := by simp [S,Erdos1165.position_zero]
    have r := base_le (show 0≤B by linarith) (j+2)
    refine ⟨fun _ => 0,rfl,by simp,fun _ _ => ?_,?_,by simp⟩
    · simpa [finish,eq] using hz
    · intro i hi; change i ≤ 0 at hi; have zero : i=0 := by omega
      rw [zero,eq]; exact (sub_le_sub_right r 1).trans hz.1
  | cons b bs ih =>
    obtain ⟨⟨n,y⟩,now,tail⟩ := Set.mem_iUnion.mp hw
    have now' : w ∈ WalkRestart.past n ⁻¹' record hB cap j b z (n,y) := now
    obtain ⟨eq,pre⟩ := before hB cap j b z w now'
    have nt : 0<n := positive_time hB cap j b z w hz now'
    have near := next_valid hB cap j b ok.1 z (n,y) (Set.nonempty_iff_ne_empty.mp ⟨_,now'⟩)
    obtain ⟨t,t0,inc,vis,aways,marks⟩ := ih (move j b) ok.2 y near tail
    have shifted (a : ℕ) : S z (n+a) w = S y a (WalkRestart.future n w) := by rw [restart,eq]
    refine ⟨ticks n t,rfl,?_,?_,?_,?_⟩
    · intro i hi; cases i with
      | zero => simpa [ticks,t0] using nt
      | succ i => exact Nat.add_lt_add_left (inc i (by simpa using hi)) n
    · intro i hi; cases i with
      | zero => simpa [ticks,finish,S,Erdos1165.position_zero] using hz
      | succ i =>
        change shell (start B (finish (move j b) (bs.take i))) (S z (n+t i) w)
        rw [shifted]; exact vis i (by simpa using hi)
    · intro i hi
      change i ≤ n+t bs.length at hi
      by_cases early : i<n
      · linarith [pre i early]
      · obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt early)
        subst i; rw [shifted]; exact aways a (by omega)
    · intro P J valid marked i hi bit
      obtain ⟨l,rec,cont⟩ := Set.mem_iUnion.mp marked
      have rec' := MarkedWord.step_subset P j b (J 0) valid.1 z l rec
      have key : (n,y)=l := by
        by_contra no
        have dis := (ReflectedLevels.kernel hB cap).disj (j,z) (show (b,(n,y)) ≠ (b,l) from fun e => no (Prod.mk.inj e).2)
        exact Set.disjoint_left.mp dis now' rec'
      subst l
      cases i with
      | zero =>
        change WalkRestart.past (n+t 0-0) (WalkRestart.future 0 w) ∈ P.label (S z 0 w) (n+t 0-0,S z (n+t 0) w)
        rw [t0,Nat.add_zero,Nat.sub_zero,show S z 0 w=z by simp [S,Erdos1165.position_zero]]
        change WalkRestart.past n (WalkRestart.future 0 w) ∈ P.label z (n,S z n w)
        rw [eq]
        have ew : WalkRestart.future 0 w=w := by funext i; simp [WalkRestart.future]
        rw [ew]; simpa [MarkedWord.step,bit] using rec
      | succ i =>
        have k := marks P (MarkedWord.tail J) valid.2 cont i (by simpa using hi) bit
        have cf : WalkRestart.future (n+t i) w = WalkRestart.future (t i) (WalkRestart.future n w) := by
          funext a; simp [WalkRestart.future,Nat.add_assoc]
        change WalkRestart.past (n+t (i+1)-(n+t i)) (WalkRestart.future (n+t i) w) ∈
          P.label (S z (n+t i) w) (n+t (i+1)-(n+t i),S z (n+t (i+1)) w)
        rw [Nat.add_sub_add_left,cf,shifted,shifted]; exact k

end
end ObservedReturns

namespace CycleVisits
open Set PlanarExcursion RadialMarks LevelTrace CollarCycles
open PointHitting (length)
noncomputable section

theorem ordered (h g : Hop) (same : h.inner=g.inner) (top : h.outer=g.outer) (hb : h.inward=false) (gb : g.inward=false)
    (u : ℝ) (protect : h.inner < u) (outside : u+1 < h.outer) (k : ℕ) (z : Site) (d : ℕ)
    {w : Path} (touch : length (S z d w) ≤ h.inner) (near : length z ≤ u+1)
    (hw : w ∈ cycles h g u k z) :
    ∃ i o : ℕ → ℕ, ∀ q<k, i q < o q ∧ o q < d ∧ length (S z (i q) w) ≤ u+1 ∧ h.outer ≤ length (S z (o q) w) ∧
      (q+1<k → o q < i (q+1)) := by
  induction k generalizing h z d w with
  | zero => exact ⟨fun _ => 0,fun _ => 0,by simp⟩
  | succ k ih =>
    obtain ⟨⟨a,y⟩,first,rest⟩ := Set.mem_iUnion.mp hw
    obtain ⟨⟨b,v⟩,back,tail⟩ := Set.mem_iUnion.mp rest
    obtain ⟨⟨hit,pre⟩,endA,_⟩ := LevelTrace.label_iff.mp first
    obtain ⟨⟨low,preB⟩,endB,valid⟩ := InwardReturn.label_iff.mp back
    change S z a w=y at endA
    change S y b (WalkRestart.future a w)=v at endB
    have farA : h.outer ≤ length (S z a w) := by simpa [RadialMarks.hit,hb] using hit
    have ad : a≤d := by by_contra! no; exact (pre d no).1.not_ge touch
    have a0 : 0<a := by
      by_contra! zero
      have eq : a=0 := by omega
      rw [eq] at farA
      simp only [S,Erdos1165.position_zero,add_zero] at farA
      linarith
    have p : length (S y (d-a) (WalkRestart.future a w)) ≤ h.inner := by rw [←endA,←restart,Nat.add_sub_of_le ad]; exact touch
    have bd : b≤d-a := by by_contra! no; exact (preB _ no).not_ge (p.trans protect.le)
    have b0 : 0<b := by
      by_contra! zero; have e : b=0 := by omega
      change length (S y b (WalkRestart.future a w)) ≤ u at low
      rw [e] at low; simp only [S,Erdos1165.position_zero,add_zero] at low
      rw [endA] at farA; linarith
    have p' : length (S v (d-a-b) (WalkRestart.future b (WalkRestart.future a w))) ≤ g.inner := by
      rw [←endB,←restart,Nat.add_sub_of_le bd,←same]; exact p
    have shift (t : ℕ) : S z (a+(b+t)) w = S v t (WalkRestart.future b (WalkRestart.future a w)) := by
      rw [restart,endA,restart,endB]
    obtain ⟨i,o,chain⟩ := ih g rfl rfl gb (same ▸ protect) (top ▸ outside) _ _ p' valid.2 tail
    let I : ℕ → ℕ := fun q => match q with | 0 => 0 | q+1 => a+(b+i q)
    let O : ℕ → ℕ := fun q => match q with | 0 => a | q+1 => a+(b+o q)
    refine ⟨I,O,?_⟩
    intro q hq
    cases q with
    | zero => exact ⟨a0,by change a<d; omega,by simpa [I,S,Erdos1165.position_zero] using near,farA,fun _ => by change a < a+(b+i 0); omega⟩
    | succ q =>
      obtain ⟨a1,a2,a3,a4,a5⟩ := chain q (by omega)
      exact ⟨by change a+(b+i q)<a+(b+o q); omega,by change a+(b+o q)<d; omega,
        by change length (S z (a+(b+i q)) w) ≤ u+1; rw [shift]; exact a3,
        by change h.outer ≤ length (S z (a+(b+o q)) w); rw [shift,top]; exact a4,
        fun l => by have r := a5 (by omega); change a+(b+o q)<a+(b+i (q+1)); omega⟩

end
end CycleVisits

namespace OrderedBlocks
noncomputable section

def slots (m K : ℕ) (row : ℕ → Finset ℕ) := (Finset.range m).biUnion (fun q => (row q).image (fun k => q*K+k))

private lemma decode (K : ℕ) (hk : 0<K) (q k : ℕ) (h : k<K) :
    (q*K+k)/K=q ∧ (q*K+k)%K=k := by
  constructor
  · rw [Nat.add_comm,Nat.add_mul_div_right _ _ hk,Nat.div_eq_of_lt h,Nat.zero_add]
  · simp [Nat.mod_eq_of_lt h]

theorem card (m K : ℕ) (hk : 0<K) (row : ℕ → Finset ℕ) (bound : ∀ q< m, ∀ k∈row q, k<K) :
    (slots m K row).card=∑ q ∈ Finset.range m, (row q).card := by
  unfold slots
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl; intro q _
    exact Finset.card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e)
  intro i hi j hj ne
  apply Finset.disjoint_left.mpr
  intro l li lj
  obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp li
  obtain ⟨b,hb,eb⟩ := Finset.mem_image.mp lj
  have u := (decode K hk i a (bound i (Finset.mem_range.mp hi) _ ha)).1
  have v := (decode K hk j b (bound j (Finset.mem_range.mp hj) _ hb)).1
  rw [ea] at u; rw [eb] at v; exact ne (u.symm.trans v)

theorem inside {m K : ℕ} (hk : 0<K) (row : ℕ → Finset ℕ) (bound : ∀ q< m, ∀ k∈row q, k<K) {i : ℕ} (h : i∈slots m K row) :
    i/K< m ∧ i%K∈row (i/K) := by
  obtain ⟨q,hq,app⟩ := Finset.mem_biUnion.mp h
  obtain ⟨k,mem,rfl⟩ := Finset.mem_image.mp app
  have hi := Finset.mem_range.mp hq
  obtain ⟨a,b⟩ := decode K hk q k (bound q hi k mem)
  simpa [a,b] using And.intro hi mem

theorem ordered {m K : ℕ} (hk : 0<K) (row : ℕ → Finset ℕ) (bound : ∀ q< m, ∀ k∈row q, k<K)
    (u v : ℕ → ℕ → ℕ) (same : ∀ q< m, ∀ k∈row q, ∀ l∈row q, k<l → v q k < u q l)
    (apart : ∀ q< m, ∀ r< m, q<r → ∀ k∈row q, ∀ l∈row r, v q k < u r l)
    {i l : ℕ} (hi : i∈slots m K row) (hl : l∈slots m K row) (h : i<l) :
    v (i/K) (i%K) < u (l/K) (l%K) := by
  obtain ⟨a,b⟩ := inside hk row bound hi
  obtain ⟨c,d⟩ := inside hk row bound hl
  rcases (Nat.div_le_div_right h.le).lt_or_eq with lt | eq
  · exact apart _ a _ c lt _ b _ d
  · have m1 := Nat.mod_add_div i K
    have m2 := Nat.mod_add_div l K
    rw [eq] at m1 b ⊢
    exact same _ c _ b _ d (by omega)

theorem transpose (m K : ℕ) (hit : ℕ → ℕ → Prop) [∀ i, DecidablePred (hit i)] :
    (∑ q ∈ Finset.range m, (((Finset.range K).filter (hit q)).card:ℝ)) =
    ∑ k ∈ Finset.range K, ∑ q ∈ Finset.range m, if hit q k then (1:ℝ) else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro q _
  simp [Finset.sum_ite]

end
end OrderedBlocks

namespace WideForestSchedule
open Filter Set MeasureTheory Real PlanarExcursion RadialMarks FactorialLadder LadderRoutes
open RadialForests ForestConcatenation ManyExcursions ReflectedWords OuterPassages
open RadiusCalibration OuterCollar SuccessfulWalk WideLocalClockScale
open PointHitting (length)
noncomputable section

def row (j n K : ℕ) {cs : List ℕ} (f : List (Tree cs)) (z : Site) (w : Path) (q : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range K).filter (fun k => w ∈ WideForestPenalty.rootEvent (WideMarkedReal.program j n k) f z q)

theorem ordered (j n m K : ℕ) (Kp : 0<K) (cs : List ℕ) (height : cs.length=n) (f : List (Tree cs)) (hf : f∈forests cs m)
    (z : Site) (hz : shell (outer j n) z) {w : Path}
    (hw : w∈ReflectedWords.event (admissible n) (level j n) (level j n) (bits cs f) z) :
    w∈GlobalPassages.schedule (base n) (nearR j n) (farR j n) (∑ q ∈ Finset.range m, (row j n K f z w q).card) z := by
  classical
  subst n
  let n := cs.length
  let s := cap j cs
  let bs := bits cs f
  let r := row j n K f z w
  let b := boundary f
  have num := roots hf
  have bound (q : ℕ) (_ : q < m) (k : ℕ) (hi : k∈r q) : k<K := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  obtain ⟨t,t0,inc,vis,avoid,marks⟩ := ObservedReturns.exists_times (admissible n) s s bs (forest_eval (admissible n) j cs m f hf).allowed z hz hw
  have block (q : ℕ) (hq : q < m) : ∃ u v : ℕ → ℕ,
      (∀ k∈r q, t (b q) ≤ u k ∧ u k<v k ∧ v k<t (b q+1) ∧ length (S z (u k) w) ≤ nearR j n+1 ∧ farR j n ≤ length (S z (v k) w)) ∧
      (∀ k∈r q, ∀ l∈r q, k<l → v k<u l) := by
    by_cases empty : (r q).Nonempty
    · let k := (r q).max' empty
      have mem : k∈r q := Finset.max'_mem _ _
      have mark := (Finset.mem_filter.mp mem).2
      have ok := (MarkedRoots.one j f q (by omega)).1
      have atQ := atBoundary j cs f q
      have nx := (next j cs f q (by omega)).1
      have bd := (atBoundary j cs f (q+1)).1
      have index : b q<bs.length := by dsimp [b,bs]; omega
      have seg := marks (WideMarkedReal.program j n k) (MarkedRoots.mark (b q)) ok mark (b q) index (by simp [MarkedRoots.mark])
      let a := t (b q)
      let d := t (b q+1)-a
      let y := S z a w
      let tail := WalkRestart.future a w
      let i : ℕ × Site := (d,S z (t (b q+1)) w)
      have e := (CyclePrefix.marked_iff (WideLocalTrips.first j n) (WideLocalTrips.again j n) rfl (nearR j n)
        (by change smallR j n<nearR j n; have g := (WideLocalTrips.first j n).innerGap; change smallR j n+1<outer j n at g; linarith [(WideLocalTrips.geom j n).1]) (k+1) y i tail).mp seg
      have near := vis (b q) atQ.1
      change shell (start (base n) (finish (cap j cs) ((bits cs f).take (boundary f q)))) y at near
      rw [atQ.2] at near
      have yn : length y ≤ nearR j n+1 := by
        have yn : length y ≤ outer j n+1 := near.2
        linarith [(WideLocalTrips.geom j n).1]
      have g := (WideLocalTrips.first j n).innerGap
      change smallR j n+1<outer j n at g
      obtain ⟨U,V,p⟩ := CycleVisits.ordered (WideLocalTrips.first j n) (WideLocalTrips.again j n) rfl rfl rfl rfl (nearR j n)
        (by change smallR j n<nearR j n; linarith [(WideLocalTrips.geom j n).1]) (WideLocalTrips.geom j n).2 (k+1) y d (InwardReturn.label_iff.mp e.1).1.1 yn e.2
      have endTime : a+d=t (b q+1) := Nat.add_sub_of_le (inc (b q) index).le
      have tr (v : ℕ) : S z (a+v) w=S y v tail := restart z a v w
      refine ⟨fun l => a+U l,fun l => a+V l,?_,?_⟩
      · intro l hl
        have sm := Finset.le_max' _ l hl
        have good := p l (by change l≤k at sm; omega)
        exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left good.1 _,by rw [←endTime]; exact Nat.add_lt_add_left good.2.1 _,
          by rw [tr]; exact good.2.2.1,by rw [tr]; exact good.2.2.2.1⟩
      · intro l hl g' hg lt
        have up : g'≤k := Finset.le_max' _ g' hg
        have jump := (p l (by omega)).2.2.2.2 (by omega)
        have last := (p g' (by omega)).1
        have monot (i h : ℕ) (lt : i<h) (bound : h<k+1) : U i<U h :=
          OuterPassages.increasing U (n:=k+1-1) (by intro i hi; exact (p i (by omega)).1.trans ((p i (by omega)).2.2.2.2 (by omega))) lt (by omega)
        rcases (Nat.succ_le_of_lt lt).lt_or_eq with more | eq
        · exact Nat.add_lt_add_left (jump.trans (monot _ _ more (by omega))) _
        · exact Nat.add_lt_add_left (eq ▸ jump) _
    · have er := Finset.not_nonempty_iff_eq_empty.mp empty
      exact ⟨fun _ => 0,fun _ => 0,by simp [er],by simp [er]⟩
  let U (q : ℕ) := if h : q < m then (block q h).choose else fun _ => 0
  let V (q : ℕ) := if h : q < m then (block q h).choose_spec.choose else fun _ => 0
  have obs (q : ℕ) (h : q < m) := (by simpa only [U,V,dif_pos h] using (block q h).choose_spec.choose_spec :
    (∀ k∈r q, t (b q) ≤ U q k ∧ U q k<V q k ∧ V q k<t (b q+1) ∧ length (S z (U q k) w) ≤ nearR j n+1 ∧ farR j n ≤ length (S z (V q k) w)) ∧
    (∀ k∈r q, ∀ l∈r q, k<l → V q k<U q l))
  let J := OrderedBlocks.slots m K r
  have apart (q : ℕ) (hq : q < m) (g : ℕ) (hg : g < m) (lt : q<g) (k : ℕ) (hk : k∈r q) (l : ℕ) (hl : l∈r g) : V q k < U g l := by
    have nx := (next j cs f q (by omega)).1
    have bd : b (q+1)≤b g := by
      rcases (Nat.succ_le_of_lt lt).lt_or_eq with lt | eq
      · exact (OuterPassages.increasing b (n:=m) (fun u hu => by have w := (next j cs f u (by omega)).1; dsimp [b]; omega) lt hg.le).le
      · change q+1=g at eq; rw [eq]
    have before := OuterPassages.increasing t inc (nx.trans_le bd) (atBoundary j cs f g).1
    exact ((obs q hq).1 k hk).2.2.1.trans (before.trans_le ((obs g hg).1 l hl).1)
  refine ⟨J,(OrderedBlocks.card m K Kp r bound).ge,fun i => U (i/K) (i%K),fun i => V (i/K) (i%K),?_,?_,?_⟩
  · intro i hi
    obtain ⟨a,b⟩ := OrderedBlocks.inside Kp r bound hi
    have v := (obs _ a).1 _ b
    exact ⟨v.2.1,v.2.2.2⟩
  · intro i hi l hl lt
    exact OrderedBlocks.ordered Kp r bound U V (fun q h => (obs q h).2) apart hi hl lt
  · intro i hi a ha
    obtain ⟨h,mem⟩ := OrderedBlocks.inside Kp r bound hi
    have lim := ((obs _ h).1 _ mem).2.2.1
    have nx := (next j cs f (i/K) (by omega)).1
    have fin := (atBoundary j cs f (i/K+1)).1
    exact avoid a (ha.trans (lim.trans (OuterPassages.increasing t inc (nx.trans_le fin) le_rfl)).le)

end
end WideForestSchedule

namespace WideSmallClockQuota
open Filter Real Set PlanarExcursion BranchScaling WindowLaw SuccessfulWalk WideLocalClockScale
open scoped Topology
noncomputable section

def size (j n : ℕ) := (n+2)^69*((n+(j+3)).factorial)^3

lemma cast_size (j n : ℕ) : (size j n:ℝ)=disc j n := by
  simp only [size,disc,RadiusCalibration.outer,LadderRoutes.start,FactorialLadder.radius,base,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat]
  rw [show j+n+1+2=n+(j+3) by omega]
  rw [show (69:ℕ)=64+5 by decide,pow_add]; ring

def quota (j n : ℕ) := log (disc j n)^2/log (log (disc j n))

private lemma good : ∀ᶠ n : ℕ in atTop, 0<(n:ℝ) ∧ 0<L n := by
  filter_upwards [eventually_ge_atTop 2] with n h
  have np : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  exact ⟨by linarith,log_pos np⟩

lemma quota_scale (j : ℕ) : Tendsto (fun n => quota j n/scale n) atTop (𝓝 9) := by
  have h := ((logscale j).pow 2).div (loglog j) (by norm_num)
  apply Tendsto.congr' _ (by convert h using 2 <;> norm_num)
  filter_upwards [good] with n p
  change (log (disc j n)/deltaScale n)^2/(log (log (disc j n))/L n)=_
  unfold quota scale deltaScale; field_simp [p.1.ne',p.2.ne'] <;> ring

def fraction (K : ℕ) (ε : ℝ) := ∑ k ∈ Finset.range K, (WideTripRates.rate k-ε)

lemma fraction_eq (K : ℕ) (ε : ℝ) : fraction K ε = 1-(67/70:ℝ)^K-K*ε := by
  induction K with
  | zero => simp [fraction]
  | succ K ih =>
    unfold fraction at ih ⊢
    rw [Finset.sum_range_succ,ih,WideTripRates.rate,pow_succ,Nat.cast_succ]; ring

theorem choose {c ζ : ℝ} (p : 0<ζ) (gap : 9*c < ζ) :
    ∃ K : ℕ, 0<K ∧ ∃ ε : ℝ, 0<ε ∧ 9*c < fraction K ε*ζ := by
  have near := (tendsto_const_nhds (x:=ζ)).mul WideTripExpectation.limit
  have f := near.eventually (lt_mem_nhds (show 9*c<ζ*1 by linarith))
  obtain ⟨K,hk,limit⟩ := (eventually_ge_atTop 1 |>.and f).exists
  let ε := (ζ*(1-(67/70:ℝ)^K)-9*c)/(2*K*ζ)
  change 9*c < ζ*(1-(67/70:ℝ)^K) at limit
  have kpos : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  have pos : 0<ε := div_pos (sub_pos.mpr limit) (by positivity)
  refine ⟨K,by omega,ε,pos,?_⟩
  rw [fraction_eq]
  have eq : ((K:ℝ)*ε)*ζ=(ζ*(1-(67/70:ℝ)^K)-9*c)/2 := by dsimp [ε]; field_simp [kpos.ne',p.ne'] <;> ring
  nlinarith

theorem spare {ζ β c : ℝ} (hp : 0<ζ) (gap : 9*c < β*ζ) (j : ℕ)
    (a : ℕ → ℕ) (h : ∀ᶠ n in atTop, near ζ (n+1) (a n)) :
    ∀ᶠ n in atTop, c*quota j n + 2 < β*(a n:ℝ)-1 := by
  have inv := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have il := tendsto_inv_atTop_zero.comp log_top
  have r := ((tendsto_const_nhds (x:=β)).mul (QuotaCount.root_scale hp a h)).sub
    ((tendsto_const_nhds (x:=c)).mul (quota_scale j))
  have s := ((tendsto_const_nhds (x:=(3:ℝ))).mul (inv.pow 2)).mul il
  have sep : 0 < β*ζ-c*9 := by linarith
  filter_upwards [good, 
    (by simpa using (r.sub s).eventually (lt_mem_nhds (by simpa using sep : 0 < β*ζ-c*9-3*0^2*0)) : 
      ∀ᶠ n : ℕ in atTop, 0 < β*((a n:ℝ)/scale n)-c*(quota j n/scale n)-3*((n:ℝ)⁻¹)^2*(L n)⁻¹)] with n p sn
  have pos : 0 < scale n := by unfold scale; positivity [p.1,p.2]
  have eq : 3*((n:ℝ)⁻¹)^2*(L n)⁻¹=3/scale n := by unfold scale; ring
  rw [eq] at sn
  have k : 0 < (β*(a n:ℝ)-c*quota j n-3)/scale n := by
    simpa only [sub_div,mul_div_assoc] using sn
  have pos' := (div_pos_iff.mp k).resolve_right (fun h => pos.not_gt h.2)
  linarith [pos'.1]

end
end WideSmallClockQuota

namespace WideCompactSchedule
open Filter Real Set MeasureTheory PlanarExcursion RadialMarks LadderRoutes
open RadialForests ForestConcatenation ManyExcursions WindowProfiles
open SuccessfulWalk RadiusCalibration OuterCollar WideLocalClockScale
noncomputable section

theorem subset (ζ ε : ℝ) (j n m K k : ℕ) (kp : 0<K) (hm : 0 < m) (z : Site) (hz : shell (outer j n) z)
    (sufficient : (k:ℝ) ≤ m*WideSmallClockQuota.fraction K ε) :
    WideWindowClock.event ζ ε j n m K z ⊆ GlobalPassages.schedule (base n) (nearR j n) (farR j n) k z := by
  classical
  rintro w ⟨accepted,kept⟩
  obtain ⟨cs,h⟩ := Set.mem_iUnion.mp accepted
  obtain ⟨hc,h⟩ := Set.mem_iUnion.mp h
  obtain ⟨bs,h⟩ := Set.mem_iUnion.mp h
  obtain ⟨word,walk⟩ := Set.mem_iUnion.mp h
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp word
  have ht := (shape hc).1
  subst n
  let n := cs.length
  let r := WideForestSchedule.row j n K f z w
  let hit (q l : ℕ) := w∈WideForestPenalty.rootEvent (WideMarkedReal.program j n l) f z q
  have ok (l : ℕ) (hl : l∈Finset.range K) : (m:ℝ)*(WideTripRates.rate l-ε) ≤ ∑ q ∈ Finset.range m, if hit q l then (1:ℝ) else 0 := by
    have pass : w∉WideProfilePenalty.excluded ζ j n m (WideMarkedReal.program j n l) (WideTripRates.rate l) ε z := by
      intro bad; exact kept (Set.mem_iUnion₂.mpr ⟨l,hl,bad⟩)
    have notBad : w∉WideForestPenalty.bad (WideMarkedReal.program j n l) f m (WideTripRates.rate l) ε z :=
      fun e => pass (Set.mem_iUnion₂.mpr ⟨cs,hc,Set.mem_iUnion₂.mpr ⟨f,hf,e⟩⟩)
    have lower : WideTripRates.rate l-ε < ConditionalTally.tally m (WideForestPenalty.rootEvent (WideMarkedReal.program j n l) f z) w/(m:ℝ) := by
      apply lt_of_not_ge; intro e; exact notBad ⟨walk,e⟩
    have h := (lt_div_iff₀ (by exact_mod_cast hm : (0:ℝ)< m)).mp lower
    simpa [ConditionalTally.tally,Set.indicator,hit,mul_comm] using h.le
  let L := ∑ q ∈ Finset.range m, (r q).card
  have big : (k:ℝ) ≤ L := by
    apply sufficient.trans
    unfold WideSmallClockQuota.fraction
    rw [Finset.mul_sum]
    have v := (Finset.sum_le_sum ok).trans_eq (OrderedBlocks.transpose m K hit).symm
    simpa [L,r,WideForestSchedule.row,hit] using v
  obtain ⟨J,cap,u,v,vis,order,stay⟩ := WideForestSchedule.ordered j n m K kp cs rfl f hf z hz walk
  exact ⟨J,(by exact_mod_cast big : k≤L).trans cap,u,v,vis,order,stay⟩

end
end WideCompactSchedule

namespace WideCompactOrigin
open Filter Set MeasureTheory Real PlanarExcursion RadialMarks
open WindowLaw WindowProfiles SuccessfulWalk RadiusCalibration WideLocalClockScale
open PointHitting (length)
open scoped Topology
noncomputable section

def target (j n : ℕ) (x : Site) := disc j n/4 ≤ length x ∧ length x ≤ disc j n

def event (ζ ε : ℝ) (j n m K : ℕ) (x : Site) := ReturnKernel.bind (InwardReturn.label (outer j n) (-x)) (WideWindowClock.event ζ ε j n m K)

lemma meas (ζ ε : ℝ) (j n m K : ℕ) (z : Site) : MeasurableSet (WideWindowClock.event ζ ε j n m K z) := by
  apply MeasurableSet.diff
  · apply MeasurableSet.iUnion; intro cs
    apply MeasurableSet.iUnion; intro hc
    apply MeasurableSet.iUnion; intro bs
    apply MeasurableSet.iUnion; intro hf
    exact ReflectedWords.measurable_event _ _ _ _ _
  · apply MeasurableSet.iUnion; intro k
    apply MeasurableSet.iUnion; intro inK
    apply MeasurableSet.iUnion; intro cs
    apply MeasurableSet.iUnion; intro hc
    apply MeasurableSet.biUnion (RadialForests.forests cs m).countable_toSet; intro f hf
    apply MeasurableSet.inter (ReflectedWords.measurable_event _ _ _ _ _)
    have mt : Measurable (ConditionalTally.tally m (WideForestPenalty.rootEvent (WideMarkedReal.program j n k) f z)) := by
      apply Finset.measurable_fun_sum; intro i hi
      exact measurable_const.indicator (MarkedWord.measurable _ _ _ _ _)
    exact measurableSet_le (mt.div_const (m:ℝ)) (measurable_const (a:=WideTripRates.rate k-ε))

lemma measurable (ζ ε : ℝ) (j n m K : ℕ) (x : Site) : MeasurableSet (event ζ ε j n m K x) := ReturnKernel.measurable _ _ (meas _ _ _ _ _ _)

private theorem uniform {ζ ε η : ℝ} (hp : 0<ζ) (ep : 0<ε) (he : 0<η) (j K : ℕ) (a : ℕ → ℕ)
    (hw : ∀ᶠ n in atTop, near ζ (n+1) (a n)) :
    ∀ᶠ n in atTop, ∀ y, shell (outer j n) y → |μ.real (WideWindowClock.event ζ ε j n (a n) K y)/success ζ j n (a n)-1| < η := by
  classical
  let bad (n : ℕ) (z : Site) := shell (outer j n) z ∧ ¬ |μ.real (WideWindowClock.event ζ ε j n (a n) K z)/success ζ j n (a n)-1| < η
  let z (n : ℕ) := if h : ∃ y, bad n y then h.choose else QuotaCount.axis (outer j n)
  have fails n (h : ∃ y, bad n y) : bad n (z n) := by simpa only [z,dif_pos h] using h.choose_spec
  have valid n : shell (outer j n) (z n) := by
    by_cases h : ∃ y, bad n y
    · exact (fails n h).1
    · simpa only [z,dif_neg h] using QuotaCount.axis_shell (QuotaCount.outer_nonneg j n)
  filter_upwards [(WideWindowClock.relative hp ep j K a hw z valid).eventually (Metric.ball_mem_nhds _ he)] with n v y hy
  by_contra bad
  exact (fails n ⟨y,hy,bad⟩).2 (by simpa [Real.dist_eq] using v)

theorem mass {ζ ε η : ℝ} (hp : 0<ζ) (ep : 0<ε) (he : 0<η) (j K : ℕ) (a : ℕ → ℕ)
    (hw : ∀ᶠ n in atTop, near ζ (n+1) (a n)) :
    ∀ᶠ n in atTop, ∀ x, target j n x → |μ.real (event ζ ε j n (a n) K x)/success ζ j n (a n)-1| < η := by
  let η' := min (η/2) (1/2:ℝ)
  have et : 0 < η' := lt_min (by linarith) (by norm_num)
  have es : η' < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have eh : η' ≤ 1/2 := min_le_right _ _
  have pp := (tendsto_add_atTop_nat 1).eventually (WindowSum.parent_pos hp)
  filter_upwards [uniform hp ep et j K a hw,hw,pp,eventually_ge_atTop 2] with n r w pp hn x hx
  let H := success ζ j n (a n)
  have pos : 0<H := SuccessfulChain.pos hp _ _ _ (pp _ w)
  have rp := large j n
  have nx : outer j n ≤ length (-x) := by
    rw [GlobalPassages.length_neg]
    have left := hx.1
    have extra := disc_lower j n
    have np : (2:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [extra,mul_nonneg (sub_nonneg.mpr np) (show 0 ≤ outer j n by linarith)]
  have lim := ReturnKernel.back (by linarith : 2<outer j n) (-x) nx (WideWindowClock.event ζ ε j n (a n) K)
    (meas _ _ _ _ _ _) (p:=(1-η')*H) (q:=(1+η')*H) (by positivity [show 0≤1-η' by linarith]) (by positivity) (by
      intro y hy
      obtain ⟨l,u⟩ := abs_lt.mp (r y hy)
      exact ⟨(le_div_iff₀ pos).mp (by linarith),(div_le_iff₀ pos).mp (by linarith)⟩)
  change (1-η')*H ≤ μ.real (event ζ ε j n (a n) K x) ∧ μ.real (event ζ ε j n (a n) K x) ≤ (1+η')*H at lim
  change |μ.real (event ζ ε j n (a n) K x)/H-1| < η
  rw [abs_lt]
  constructor <;> linarith [(le_div_iff₀ pos).mpr lim.1,(div_le_iff₀ pos).mpr lim.2]

theorem subset {ζ c ε : ℝ} (hp : 0<ζ) (hc : 0<c) (j K : ℕ) (kp : 0<K) (gap : 9*c < WideSmallClockQuota.fraction K ε*ζ)
    (a : ℕ → ℕ) (hw : ∀ᶠ n in atTop, near ζ (n+1) (a n)) :
    ∀ᶠ n in atTop, ∀ x, target j n x → event ζ ε j n (a n) K x ⊆
      {w | ∃ t, ExcursionCover.endsAt (2*(WideSmallClockQuota.size j n)) (AnnulusScale.launch (WideSmallClockQuota.size j n))
        (ExcursionCover.count c (WideSmallClockQuota.size j n)) 0 w t ∧ ∀ i≤t, S 0 i w ≠ x} := by
  have qp := (WideSmallClockQuota.quota_scale j).eventually (lt_mem_nhds (show (0:ℝ)<9 by norm_num))
  have pp := (tendsto_add_atTop_nat 1).eventually (WindowSum.parent_pos hp)
  filter_upwards [WideSmallClockQuota.spare hp gap j a hw,qp,hw,pp,eventually_ge_atTop 2] with n enough qp wn pp hn x hx w hw
  let M := WideSmallClockQuota.size j n
  have eq : (M:ℝ)=disc j n := WideSmallClockQuota.cast_size _ _
  have qeq : AnnulusScale.quota M=WideSmallClockQuota.quota j n := by simp only [AnnulusScale.quota,AnnulusScale.L,eq,WideSmallClockQuota.quota]
  have np : 1 < (n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have sp : 0<BranchScaling.scale n := by unfold BranchScaling.scale BranchScaling.L; positivity [log_pos np,show (0:ℝ)<n by linarith]
  have qp := (div_pos_iff.mp qp).resolve_right (fun v => sp.not_gt v.2)
  have fl := Nat.floor_le (mul_nonneg hc.le qp.1.le)
  have card : ((ExcursionCover.count c M:ℕ):ℝ) ≤ (a n:ℝ)*WideSmallClockQuota.fraction K ε := by
    simp only [ExcursionCover.count,Nat.cast_add,Nat.cast_one,qeq]
    nlinarith
  obtain ⟨⟨t,y⟩,rec,tail⟩ := Set.mem_iUnion.mp hw
  obtain ⟨⟨_,before⟩,ends,valid⟩ := InwardReturn.label_iff.mp rec
  have path := WideCompactSchedule.subset ζ ε j n (a n) K (ExcursionCover.count c M) kp (pp _ wn) y valid card tail
  have tr (i : ℕ) : S (-x) i w=S 0 i w-x := by unfold S; abel
  have d := disc_large j n
  have l := log_nonneg (show 1≤disc j n by linarith)
  have launch : AnnulusScale.launch M=disc j n*(log (disc j n))^3 := by simp only [AnnulusScale.launch,AnnulusScale.L,eq]
  apply GlobalPassages.from_schedule (B:=base n) (s:=nearR j n) (T:=farR j n) (t₀:=t)
  · linarith [admissible n]
  · rw [launch]; exact mul_nonneg (disc_pos j n).le (pow_nonneg l _)
  · change nearR j n+1+length x ≤ 2*(M:ℝ)
    rw [eq,nearR]; linarith [hx.2]
  · rw [launch,farR]; nlinarith [hx.2]
  · unfold ExcursionCover.count; omega
  · intro i hi same; have no := before i hi
    rw [tr,same,sub_self,GlobalPassages.length_zero] at no
    linarith [large j n]
  · change S (-x) t w=y at ends
    rw [tr] at ends; rw [ends]; exact path

end
end WideCompactOrigin

namespace WideScreenGrid
open Filter Set MeasureTheory Real PlanarExcursion
open scoped Topology
noncomputable section

private abbrev Index (n : ℕ) := Fin (n/8) × Fin (n/8)

private def grid (n : ℕ) : Index n ↪ Site where
  toFun p := ((n/2+1+p.1.val : ℕ), (p.2.val:ℕ))
  inj' := by
    rintro ⟨a,b⟩ ⟨a',b'⟩ h
    have eq : a.val = a'.val ∧ b.val = b'.val := by simpa using h
    exact Prod.ext (Fin.ext eq.1) (Fin.ext eq.2)

private lemma grid_bounds {n : ℕ} (hn : 16 ≤ n) (i : Index n) :
    grid n i ∈ Erdos1164.openDisc n ∧ (n:ℝ)/2 ≤ PointHitting.length (grid n i) ∧
      PointHitting.length (grid n i) ≤ n := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := i
  let X := n/2+1+a
  have hs : X + b < n := by dsimp [X]; omega
  have hx : n ≤ 2*X := by dsimp [X]; omega
  have sum : (X:ℝ)+b < n := by exact_mod_cast hs
  have lo : (n:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast hx
  have inside : (X:ℝ)^2+(b:ℝ)^2 < (n:ℝ)^2 := by
    have sq := (sq_lt_sq₀ (show 0 ≤ (X:ℝ)+b by positivity) (by positivity)).mpr sum
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) X) (Nat.cast_nonneg (α:=ℝ) b)]
  let z : Site := (X,b)
  change z ∈ Erdos1164.openDisc n ∧ _ ≤ PointHitting.length z ∧ PointHitting.length z ≤ _
  have energy : PointHitting.length z ^ 2 = (X:ℝ)^2+(b:ℝ)^2 := by
    simp [PointHitting.length_sq,E,LatticeAnnulus.energy,z]
  have xp : (0:ℤ) ≤ X := by positivity
  have bp : (0:ℤ) ≤ b := by positivity
  have xi : (X:ℤ)+(b:ℤ) < n := by exact_mod_cast hs
  constructor
  · change (X:ℤ)^2+(b:ℤ)^2 < (n:ℤ)^2
    exact_mod_cast inside
  constructor
  · have xle : (X:ℝ) ≤ PointHitting.length z := by
      apply (sq_le_sq₀ (by positivity) (PointHitting.length_nonneg _)).mp
      rw [energy]; linarith [sq_nonneg (b:ℝ)]
    linarith
  · apply (sq_le_sq₀ (PointHitting.length_nonneg _) (by positivity)).mp
    rw [energy]; exact inside.le

def box (n : ℕ) : Finset Site := Finset.univ.map (grid n)

lemma card (n : ℕ) : (box n).card=(n/8)^2 := by simp [box,Index,pow_two]

lemma inside {n : ℕ} (hn : 16≤n) {x : Site} (hx : x∈box n) :
    x ∈ Erdos1164.openDisc n ∧ (n:ℝ)/2 ≤ PointHitting.length x ∧ PointHitting.length x ≤ n := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
  exact grid_bounds hn i

lemma size_ge (j n : ℕ) : n+2 ≤ WideSmallClockQuota.size j n := by
  have p : n+2 ≤ (n+2)^69 := Nat.le_self_pow (by decide) _
  exact p.trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.factorial_pos _) _))

lemma targets {j n : ℕ} (hn : 16≤n) {x : Site} (hx : x∈box (WideSmallClockQuota.size j n)) :
    WideCompactOrigin.target j n x := by
  have hi := inside (le_trans (by omega : 16≤n+2) (size_ge j n)) hx
  rw [WideSmallClockQuota.cast_size] at hi
  exact ⟨by linarith [hi.2.1,WideLocalClockScale.disc_pos j n],hi.2.2⟩

lemma population {n : ℕ} (hn : 16≤n) : (n:ℝ)^2/256 ≤ ((box n).card:ℝ) := by
  have h : (n:ℝ) ≤ 16*((n/8:ℕ):ℝ) := by exact_mod_cast (show n ≤ 16*(n/8) by omega)
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg n) h 2
  rw [card,Nat.cast_pow]; nlinarith

end
end WideScreenGrid

namespace WideIndex
open Filter Real BranchScaling
open scoped Topology
noncomputable section

abbrev size := WideSmallClockQuota.size 0
def index (m : ℕ) := Nat.findGreatest (fun k => size k ≤ m) m

lemma size_top : Tendsto size atTop atTop :=
  tendsto_atTop_mono (f:=id) (fun n => by simpa using (show n ≤ size n by linarith [WideScreenGrid.size_ge 0 n])) tendsto_id

lemma bounds : ∀ᶠ m : ℕ in atTop, size (index m) ≤ m ∧ m < size (index m+1) := by
  filter_upwards [eventually_ge_atTop (size 0)] with m hm
  have lo : size (index m) ≤ m := Nat.findGreatest_spec (P:=fun k => size k ≤ m) (Nat.zero_le m) hm
  have gap := WideScreenGrid.size_ge 0 (index m)
  change index m+2 ≤ size (index m) at gap
  have hi := Nat.findGreatest_is_greatest (P:=fun k => size k ≤ m) (n:=m) (k:=index m+1) (Nat.lt_succ_self _) (by omega)
  exact ⟨lo,lt_of_not_ge hi⟩

lemma index_top : Tendsto index atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (size k),eventually_ge_atTop k] with m hm hk
  exact Nat.le_findGreatest (P:=fun k => size k ≤ m) hk hm

lemma next_top : Tendsto (fun m => index m+1) atTop atTop := (tendsto_add_atTop_nat 1).comp index_top

lemma delta_ratio : Tendsto (fun n => deltaScale (n+1)/deltaScale n) atTop (𝓝 1) := by
  have inv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have res := ((tendsto_const_nhds (x:=(1:ℝ))).add inv).mul (RadiusCalibration.shift_log 1)
  apply Tendsto.congr' _ (by simpa using res)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have np : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  change (1+(n:ℝ)⁻¹)*(L (n+1)/L n)=_
  unfold deltaScale
  push_cast
  field_simp [np] <;> ring

lemma ratio : Tendsto (fun n => L (size (n+1))/L (size n)) atTop (𝓝 1) := by
  have scale : Tendsto (fun n => L (size n)/deltaScale n) atTop (𝓝 3) := by
    simpa only [L,size,WideSmallClockQuota.cast_size] using WideLocalClockScale.logscale 0
  have res := (((scale.comp (tendsto_add_atTop_nat 1)).mul delta_ratio).div scale (by norm_num))
  apply Tendsto.congr' _ (by convert res using 2 <;> norm_num)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h1 : 1 < (n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have hn1 : 1 < ((n+1:ℕ):ℝ) := by exact_mod_cast (show 1<n+1 by omega)
  have d : 0 < deltaScale n := mul_pos (by linarith) (log_pos h1)
  have e : 0 < deltaScale (n+1) := mul_pos (by linarith) (log_pos hn1)
  have s : 0 < L (size n) := log_pos (by exact_mod_cast (show 1<size n by linarith [WideScreenGrid.size_ge 0 n]))
  change (L (size (n+1))/deltaScale (n+1))*(deltaScale (n+1)/deltaScale n)/(L (size n)/deltaScale n)=_
  field_simp [s.ne',e.ne',d.ne']

end
end WideIndex

namespace Uncovered
open MeasureTheory Set Filter PlanarExcursion ExcursionCover WitnessTrip
open scoped Topology ENNReal
noncomputable section

private def firstInner (r : ℝ) (z : Site) (w : Path) (j : ℕ) :=
  E (S z j w) ≤ r^2 ∧ ∀ i < j, r^2 < E (S z i w)

private lemma first_unique {r : ℝ} {z : Site} {w : Path} {i j : ℕ}
    (hi : firstInner r z w i) (hj : firstInner r z w j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((not_lt_of_ge hi.1) (hj.2 _ h))
  · exact h
  · exact False.elim ((not_lt_of_ge hj.1) (hi.2 _ h))

private lemma trip_unique {r s : ℝ} {z : Site} {w : Path} {i j : ℕ}
    (hi : trip r s z w i) (hj : trip r s z w j) : i = j := by
  obtain ⟨a,hai,ha,hpa,hi,hpi⟩ := hi
  obtain ⟨b,hbj,hb,hpb,hj,hpj⟩ := hj
  obtain rfl := first_unique (r := r) (z := z) (w := w) (i := a) (j := b) ⟨ha,hpa⟩ ⟨hb,hpb⟩
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((not_lt_of_ge hi) (hpj _ hai h))
  · exact h
  · exact False.elim ((not_lt_of_ge hj) (hpi _ hbj h))

private def firstLabel (r : ℝ) (z : Site) (i : ℕ × Site) : Set (Fin i.1 → Site) :=
  {v | firstInner r z (PlanarExcursion.extend v) i.1 ∧ S z i.1 (PlanarExcursion.extend v) = i.2}

private lemma first_iff {r : ℝ} {z : Site} {w : Path} {i : ℕ × Site} :
    w ∈ WalkRestart.past i.1 ⁻¹' firstLabel r z i ↔ firstInner r z w i.1 ∧ S z i.1 w = i.2 := by
  change ((_ ∧ _) ∧ _) ↔ (_ ∧ _) ∧ _
  simp only [prefix_position z w le_rfl]
  constructor <;> rintro ⟨⟨h,hp⟩,he⟩ <;> refine ⟨⟨h,fun j hj => ?_⟩,he⟩
  · rw [← prefix_position z w hj.le]; exact hp j hj
  · rw [prefix_position z w hj.le]; exact hp j hj

private lemma first_disjoint (r : ℝ) (z : Site) : Pairwise (fun i j : ℕ × Site =>
    Disjoint (WalkRestart.past i.1 ⁻¹' firstLabel r z i) (WalkRestart.past j.1 ⁻¹' firstLabel r z j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro w hi hj
  obtain ⟨hi,hei⟩ := first_iff.mp hi
  obtain ⟨hj,hej⟩ := first_iff.mp hj
  have ht := first_unique hi hj
  exact hij (Prod.ext ht (hei.symm.trans ((congrArg (fun k => S z k w) ht).trans hej)))

private def clean (z x : Site) (w : Path) (t : ℕ) := ∀ j ≤ t, S z j w ≠ x

private def cleanLabel (r s : ℝ) (z x : Site) (i : ℕ × Site) : Set (Fin i.1 → Site) :=
  {v | trip r s z (PlanarExcursion.extend v) i.1 ∧ S z i.1 (PlanarExcursion.extend v) = i.2 ∧
    clean z x (PlanarExcursion.extend v) i.1}

private lemma trip_congr {r s : ℝ} {z : Site} {v w : Path} {k : ℕ}
    (he : ∀ i ≤ k, S z i v = S z i w) (h : trip r s z v k) : trip r s z w k := by
  obtain ⟨j,hj,hi,hb,ho,hf⟩ := h
  exact ⟨j,hj,by rw [← he j hj]; exact hi,fun i hij => by rw [← he i (by omega)]; exact hb i hij,
    by rw [← he k le_rfl]; exact ho,fun i hji hik => by rw [← he i (by omega)]; exact hf i hji hik⟩

private lemma clean_iff {r s : ℝ} {z x : Site} {w : Path} {i : ℕ × Site} :
    w ∈ WalkRestart.past i.1 ⁻¹' cleanLabel r s z x i ↔
      trip r s z w i.1 ∧ S z i.1 w = i.2 ∧ clean z x w i.1 := by
  change (_ ∧ _ ∧ _) ↔ _
  rw [prefix_position z w le_rfl]
  constructor
  · rintro ⟨ht,he,hc⟩
    exact ⟨trip_congr (fun _ => prefix_position z w) ht,he,
      fun j hj => by rw [← prefix_position z w hj]; exact hc j hj⟩
  · rintro ⟨ht,he,hc⟩
    exact ⟨trip_congr (fun _ hj => (prefix_position z w hj).symm) ht,he,
      fun j hj => by rw [prefix_position z w hj]; exact hc j hj⟩

private lemma clean_disjoint (r s : ℝ) (z x : Site) : Pairwise (fun i j : ℕ × Site =>
    Disjoint (WalkRestart.past i.1 ⁻¹' cleanLabel r s z x i) (WalkRestart.past j.1 ⁻¹' cleanLabel r s z x j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro w hi hj
  obtain ⟨hi,hei,_⟩ := clean_iff.mp hi
  obtain ⟨hj,hej,_⟩ := clean_iff.mp hj
  have ht := trip_unique hi hj
  exact hij (Prod.ext ht (hei.symm.trans ((congrArg (fun k => S z k w) ht).trans hej)))

private lemma one_round {n s : ℝ} (hn : 1 ≤ n) (hs : 2 < s-n) (x z : Site)
    (hx : PointHitting.length x ≤ n) :
    (∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' cleanLabel (2*n) s z x i)) ≤
      ENNReal.ofReal (PointHitting.missBound n s) := by
  let A := firstLabel (2*n) z
  let B := fun i : ℕ × Site => PointHitting.missed s i.2 x
  have hA (i : ℕ × Site) : MeasurableSet (A i) := (Set.to_countable _).measurableSet
  have hm (i : ℕ × Site) : MeasurableSet (WalkRestart.past i.1 ⁻¹' A i) := (hA i).preimage (by unfold WalkRestart.past; fun_prop)
  have total : (∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' A i)) ≤ 1 := by
    rw [← measure_iUnion (first_disjoint _ _) hm]
    exact prob_le_one
  have bound := WalkRestart.after_stopping_bounds stepLaw (fun i : ℕ × Site => i.1) A B hA
    (fun i => PointHitting.measurable_missed _ _ _) (first_disjoint _ _) 0
    (ENNReal.ofReal (PointHitting.missBound n s)) (by
      intro i hi
      obtain ⟨v,hv⟩ := Set.nonempty_iff_ne_empty.mpr hi
      have hz : E i.2 ≤ (2*n)^2 := hv.2 ▸ hv.1.1
      rw [← PointHitting.length_sq] at hz
      have ht := PointHitting.miss_bound hn hs i.2 x
        ((sq_le_sq₀ (PointHitting.length_nonneg _) (by linarith)).mp hz) hx
      refine ⟨by positivity, ?_⟩
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (B i))]
      exact ENNReal.ofReal_le_ofReal ht)
  rw [← measure_iUnion (clean_disjoint _ _ _ _)
    (fun i => (Set.to_countable _).measurableSet.preimage (by unfold WalkRestart.past; fun_prop))]
  apply le_trans (measure_mono (t := ⋃ i : ℕ × Site, WalkRestart.past i.1 ⁻¹' A i ∩ WalkRestart.future i.1 ⁻¹' B i) ?_)
  · exact bound.2.trans (by simpa using mul_le_mul_of_nonneg_right total (by positivity))
  · intro w hw
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hw
    obtain ⟨⟨j,hj,hin,hbefore,hout,_⟩,_,hclean⟩ := clean_iff.mp hi
    refine Set.mem_iUnion.mpr ⟨(j,S z j w),first_iff.mpr ⟨⟨hin,hbefore⟩,rfl⟩,i.1-j,?_,?_⟩
    · change s^2 ≤ E (S (S z j w) (i.1-j) (WalkRestart.future j w))
      rw [← restart, Nat.add_sub_of_le hj]; exact hout
    · intro l hl
      rw [← restart]
      exact hclean _ (by omega)

private def missedRounds (r s : ℝ) (x : Site) : ℕ → Site → Set Path
  | 0, _ => univ
  | k+1, z => ⋃ i : ℕ × Site, WalkRestart.past i.1 ⁻¹' cleanLabel r s z x i ∩
      WalkRestart.future i.1 ⁻¹' missedRounds r s x k i.2

private lemma measurable_missedRounds (r s : ℝ) (x : Site) (k : ℕ) (z : Site) :
    MeasurableSet (missedRounds r s x k z) := by
  induction k generalizing z with
  | zero => exact MeasurableSet.univ
  | succ k ih =>
    refine MeasurableSet.iUnion (fun i => MeasurableSet.inter ?_ ?_)
    · exact (Set.to_countable _).measurableSet.preimage (by unfold WalkRestart.past; fun_prop)
    · exact (ih _).preimage (by unfold WalkRestart.future; fun_prop)

private lemma avoid_implies_rounds {r s : ℝ} {x : Site} (k : ℕ) (z : Site) (w : Path) (t : ℕ)
    (he : endsAt r s k z w t) (hm : clean z x w t) : w ∈ missedRounds r s x k z := by
  induction k generalizing z w t with
  | zero => exact mem_univ _
  | succ k ih =>
    obtain ⟨j,u,rfl,hj,hu⟩ := he
    refine Set.mem_iUnion.mpr ⟨(j,S z j w),clean_iff.mpr ⟨hj,rfl,fun i hi => hm i (by omega)⟩,?_⟩
    apply ih (S z j w) (WalkRestart.future j w) u hu
    intro i hi
    rw [← restart]; exact hm (j+i) (by omega)

private lemma q_nonneg {n s : ℝ} (hn : 1 ≤ n) (hs : 2 < s-n) : 0 ≤ PointHitting.missBound n s := by
  have l1 := Real.log_nonneg (show 1 ≤ (3*n)^2 by nlinarith [sq_nonneg (3*n-3)])
  have l2 := Real.log_nonneg (show 1 ≤ (s-n)^2-1 by nlinarith [sq_nonneg (s-n-2)])
  unfold PointHitting.missBound; positivity

private lemma miss_many {n s : ℝ} (hn : 1 ≤ n) (hs : 2 < s-n) (x z : Site) (k : ℕ)
    (hx : PointHitting.length x ≤ n) : μ.real (missedRounds (2*n) s x k z) ≤ PointHitting.missBound n s ^ k := by
  have hh := WalkRestart.count_bounds stepLaw (fun _ : Site => True)
    (fun (_ : Site) (i : ℕ × Site) => i.1) (fun _ (i : ℕ × Site) => i.2) (fun z => cleanLabel (2*n) s z x)
    (fun _ _ => (Set.to_countable _).measurableSet) (fun z => clean_disjoint _ _ z x)
    (missedRounds (2*n) s x) (measurable_missedRounds _ _ _) (fun _ => rfl) (fun _ _ => rfl)
    (by intros; trivial) 0 (ENNReal.ofReal (PointHitting.missBound n s))
    (fun z _ => ⟨by positivity,one_round hn hs x z hx⟩) k z trivial
  have hu := ENNReal.toReal_mono (by finiteness : ENNReal.ofReal (PointHitting.missBound n s)^k ≠ ⊤) hh.2
  simpa [measureReal_def, q_nonneg hn hs] using hu

private def discSites (n : ℕ) : Finset Site := by
  classical
  exact ((Finset.Icc (-(n:ℤ)) n) ×ˢ (Finset.Icc (-(n:ℤ)) n)).filter (fun z => z ∈ Erdos1164.openDisc n)

private lemma disc_eq (n : ℕ) : (↑(discSites n) : Set Site) = Erdos1164.openDisc n := by
  ext z
  simp only [discSites, Finset.coe_filter, Set.mem_ofPred_eq]
  constructor
  · exact fun h => h.2
  · intro hz
    refine ⟨?_,hz⟩
    change z.1^2 + z.2^2 < (n:ℤ)^2 at hz
    have h1 : |z.1| ≤ (n:ℤ) := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rw [sq_abs]; linarith [sq_nonneg z.2])
    have h2 : |z.2| ≤ (n:ℤ) := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rw [sq_abs]; linarith [sq_nonneg z.1])
    simpa [Finset.mem_product,Finset.mem_Icc,abs_le] using And.intro (abs_le.mp h1) (abs_le.mp h2)

private lemma disc_card (n : ℕ) : (discSites n).card ≤ (2*n+1)^2 := by
  classical
  unfold discSites
  apply (Finset.card_filter_le _ _).trans
  rw [Finset.card_product,Int.card_Icc]
  have h : ((n:ℤ)+1 - -(n:ℤ)).toNat = 2*n+1 := by omega
  rw [h,pow_two]

/-- A finite union bound for the disc still being uncovered after the given
number of uncensored alternating passages. -/
theorem late_bound (n : ℕ) (hn : 1 ≤ n) (s : ℝ) (hs : 2 < s-n) (k : ℕ) :
    μ.real {w | ∃ m, passages (2*n) s k 0 w m ∧
      ¬Erdos1164.Covers (fun i (w : Path) => w i) m w (Erdos1164.openDisc n)} ≤
      ((2*(n:ℝ)+1)^2) * PointHitting.missBound n s ^ k := by
  classical
  let B := fun x => missedRounds (2*n) s x k 0
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have inc : {w | ∃ m, passages (2*n) s k 0 w m ∧
      ¬Erdos1164.Covers (fun i (w : Path) => w i) m w (Erdos1164.openDisc n)} ⊆ ⋃ x ∈ discSites n, B x := by
    rintro w ⟨m,hm,hnocov⟩
    unfold Erdos1164.Covers at hnocov
    push Not at hnocov
    obtain ⟨x,hx,hmx⟩ := hnocov
    obtain ⟨t,ht,he⟩ := (passages_iff k 0 w m).mp hm
    apply Set.mem_iUnion₂.mpr
    refine ⟨x,show x ∈ (↑(discSites n) : Set Site) by rwa [disc_eq],avoid_implies_rounds _ _ _ _ he ?_⟩
    intro j hj
    simpa [S] using hmx j (hj.trans ht)
  apply (measureReal_mono (μ := μ) inc (measure_ne_top μ _)).trans
  apply (measureReal_biUnion_finset_le (discSites n) B).trans
  calc
    _ ≤ ∑ _x ∈ discSites n, PointHitting.missBound n s ^ k := by
      apply Finset.sum_le_sum
      intro x hx
      apply miss_many hn' hs x 0 k
      have hmem : x ∈ Erdos1164.openDisc n := disc_eq n ▸ (show x ∈ (↑(discSites n) : Set Site) from hx)
      change x.1^2+x.2^2<(n:ℤ)^2 at hmem
      apply (sq_le_sq₀ (PointHitting.length_nonneg x) (by positivity)).mp
      rw [PointHitting.length_sq]
      unfold E LatticeAnnulus.energy
      exact_mod_cast hmem.le
    _ = (discSites n).card * PointHitting.missBound n s ^ k := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (q_nonneg hn' hs) k)
      exact_mod_cast disc_card n

end
end Uncovered

namespace LateScale
open MeasureTheory Filter Set PlanarExcursion WitnessTrip AnnulusScale
open scoped Topology
noncomputable section

private lemma log_top : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma loglog_top : Tendsto (fun n => Real.log (L n)) atTop atTop :=
  Real.tendsto_log_atTop.comp log_top

private def D (n : ℕ) := 80 + 2*L n + 6*Real.log (L n) - 2*Real.log 2
private def U (n : ℕ) := 80 + 2*L n + 2*Real.log 3
private def Q (n : ℕ) := U n / D n

private lemma denominator : Tendsto (fun n => D n / L n) atTop (𝓝 2) := by
  have r : Tendsto (fun n => Real.log (L n) / L n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp log_top
  have h := ((tendsto_const_nhds (x := (2:ℝ))).add (r.const_mul 6)).add
    ((tendsto_const_nhds (x := 80-2*Real.log 2)).div_atTop log_top)
  simp only [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [log_top.eventually_gt_atTop 0] with n hn
  unfold D
  field_simp [hn.ne']
  ring

private lemma gap : Tendsto (fun n => (1-Q n)*L n/Real.log (L n)) atTop (𝓝 3) := by
  have num := (tendsto_const_nhds (x := (6:ℝ))).sub
    ((tendsto_const_nhds (x := 2*Real.log 2+2*Real.log 3)).div_atTop loglog_top)
  simp only [sub_zero] at num
  have h := num.div denominator (by norm_num)
  norm_num only [show (6:ℝ)/2 = 3 by norm_num] at h
  apply h.congr'
  filter_upwards [denominator.eventually (lt_mem_nhds (show (0:ℝ)<2 by norm_num)),
    log_top.eventually_gt_atTop 1] with n hD hL
  have hL' : 0 < L n := by linarith
  have d : D n ≠ 0 := fun e => by simp [e] at hD
  have ll := (Real.log_pos hL).ne'
  change (6-(2*Real.log 2+2*Real.log 3)/Real.log (L n))/(D n / L n) = _
  unfold Q
  field_simp [d,hL'.ne',ll]
  unfold D U
  ring

private lemma bounds : ∀ᶠ (n : ℕ) in atTop, 2 < launch n-n ∧
    0 ≤ PointHitting.missBound n (launch n) ∧ PointHitting.missBound n (launch n) ≤ Q n := by
  filter_upwards [eventually_ge_atTop 3, log_top.eventually_ge_atTop 2,
    denominator.eventually (lt_mem_nhds (show (0:ℝ)<2 by norm_num))] with n hn hL hD
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have lp : 0 < L n := by linarith
  have cube : 8 ≤ L n^3 := by
    calc
      8 = (2:ℝ)^3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hL 3
  have large : 8*(n:ℝ) ≤ launch n := by unfold launch; nlinarith [mul_le_mul_of_nonneg_left cube np.le]
  have half : 0 < launch n / 2 := by linarith
  have sq : (launch n/2)^2 ≤ (launch n-n)^2-1 := by
    have hh := (sq_le_sq₀ (show 0 ≤ launch n/2+1 by linarith) (show 0 ≤ launch n-n by linarith)).mpr
      (show launch n/2+1 ≤ launch n-n by linarith)
    nlinarith
  have logs : D n = 80 + Real.log ((launch n/2)^2) := by
    rw [Real.log_pow, Real.log_div (by linarith : launch n ≠ 0) (by norm_num), launch,
      Real.log_mul np.ne' (pow_ne_zero _ lp.ne'), Real.log_pow]
    unfold D L
    ring
  have Hu : U n = 80 + Real.log ((3*(n:ℝ))^2) := by
    rw [Real.log_pow,Real.log_mul (by norm_num) np.ne']
    unfold U L
    ring
  have dp : 0 < D n := (div_pos_iff_of_pos_right lp).mp hD
  have up : 0 ≤ U n := by rw [Hu]; linarith [Real.log_nonneg (show 1 ≤ (3*(n:ℝ))^2 by nlinarith [sq_nonneg ((n:ℝ)-3)])]
  have d_le : D n ≤ 80+Real.log ((launch n-n)^2-1) := by
    rw [logs]; linarith [Real.log_le_log (sq_pos_of_pos half) sq]
  unfold PointHitting.missBound Q
  rw [← Hu]
  exact ⟨by linarith,div_nonneg up (dp.le.trans d_le),div_le_div_of_nonneg_left up dp d_le⟩

/-- Above the sharp threshold, the chance of completing that many trips
while a site in the disc is still unvisited tends to zero. -/
theorem late_limit {c : ℝ} (hc : 2/3 < c) : Tendsto (fun n : ℕ => μ.real
    {w | ∃ m, passages (2*n) (launch n) (⌊c*quota n⌋₊+1) 0 w m ∧
      ¬ Erdos1164.Covers (fun i (w : Path) => w i) m w (Erdos1164.openDisc n)}) atTop (𝓝 0) := by
  have cp : 0 < c := by linarith
  obtain ⟨d,hd,hd'⟩ := exists_between (show 2/c < 3 from (div_lt_iff₀ cp).mpr (by linarith))
  have dc : 2 < d*c := (div_lt_iff₀ cp).mp hd
  have dp : 0 < d := (div_pos (by norm_num) cp).trans hd
  have lim : Tendsto (fun n => 9 * Real.exp ((2-d*c)*L n)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (log_top.const_mul_atTop_of_neg (show 2-d*c < 0 by linarith))).const_mul 9
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · exact Eventually.of_forall (fun _ => measureReal_nonneg)
  filter_upwards [bounds,gap.eventually (lt_mem_nhds hd'),eventually_ge_atTop 1,
    log_top.eventually_gt_atTop 1] with n ⟨hs,hq,hQ⟩ hgap hn hL
  have h := Uncovered.late_bound n hn _ hs (⌊c*quota n⌋₊+1)
  apply h.trans
  let k := ⌊c*quota n⌋₊+1
  let q := PointHitting.missBound n (launch n)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have lp : 0 < L n := by linarith
  have ll := Real.log_pos hL
  have hmiss : d*Real.log (L n) ≤ (1-q)*L n := by
    have H := (lt_div_iff₀ ll).mp hgap
    nlinarith [mul_le_mul_of_nonneg_right hQ lp.le, show q = PointHitting.missBound n (launch n) from rfl]
  have qq : 0 ≤ 1-q := by
    by_contra! hneg
    linarith [mul_neg_of_neg_of_pos hneg lp,mul_pos dp ll]
  have count : c*(L n)^2/Real.log (L n) ≤ (k:ℝ) := by
    have H := Nat.lt_floor_add_one (c * quota n)
    simpa [k,quota,mul_div_assoc] using H.le
  have power : d*c*L n ≤ (k:ℝ)*(1-q) := by
    calc
      d*c*L n = (d*Real.log (L n))*(c*L n/Real.log (L n)) := by field_simp
      _ ≤ ((1-q)*L n)*(c*L n/Real.log (L n)) := mul_le_mul_of_nonneg_right hmiss (by positivity)
      _ = (c*(L n)^2/Real.log (L n))*(1-q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right count qq
  have qpow : q^k ≤ Real.exp (-(d*c)*L n) := by
    calc
      q^k ≤ (Real.exp (q-1))^k := pow_le_pow_left₀ hq (by linarith [Real.add_one_le_exp (q-1)]) _
      _ = Real.exp ((k:ℝ)*(q-1)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  have ident : Real.exp (2*L n) = (n:ℝ)^2 := by
    rw [mul_comm,Real.exp_mul]
    simp [L,Real.exp_log (show 0 < (n:ℝ) by linarith)]
  calc
    _ ≤ (3*(n:ℝ))^2 * Real.exp (-(d*c)*L n) := by
      apply mul_le_mul _ qpow (pow_nonneg hq k) (sq_nonneg _)
      apply pow_le_pow_left₀ (by positivity) (by linarith)
    _ = 9*Real.exp ((2-d*c)*L n) := by
      rw [sub_mul,Real.exp_sub, ident, neg_mul,Real.exp_neg]
      ring

end
end LateScale

namespace SpatialSubsequence
open MeasureTheory Filter Set PlanarExcursion AnnulusScale Erdos1164 Erdos1165 ExcursionCover
open scoped Topology
noncomputable section

def stays (R : ℝ) (z : Site) (w : Path) (t : ℕ) := ∀ i ≤ t, E (S z i w) < R^2

def spatial (a : ℝ) (n : ℕ) : Set Path :=
  {w | ∃ m, cover n m w ∧ stays (radius a n) 0 w m}

private def completed (c a : ℝ) (n : ℕ) := rounds (2*n) (launch n) (radius a n) (count c n) 0

private lemma spatial_sandwich {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∀ᶠ n in atTop, μ.real (spatial a n) ≤ μ.real (completed c a n) + μ.real (early c n) ∧
      μ.real (completed c a n) ≤ μ.real (spatial a n) + μ.real (late c n) := by
  filter_upwards [nested_radii ha] with n ⟨hr,hrs,hgap,_⟩
  have hR : 0 < radius a n := by linarith
  have hzero : E 0 < (radius a n)^2 := by simpa [E, LatticeAnnulus.energy] using sq_pos_of_pos hR
  have inc1 : ∀ᵐ w ∂μ, w ∈ spatial a n → w ∈ completed c a n ∪ early c n := by
    filter_upwards [ae_steps] with w hw
    rintro ⟨m,hcov,hsafe⟩
    by_cases he : ∃ t ≤ m, endsAt (2*n) (launch n) (count c n) 0 w t
    · obtain ⟨t,ht,hend⟩ := he
      exact Or.inl ((rounds_iff_endsAt (by positivity) hrs hgap (count c n) 0 w hzero hw).mpr
        ⟨t,hend,fun i hi => hsafe i (hi.trans ht)⟩)
    · exact Or.inr ⟨m,hcov,he⟩
  have inc2 : ∀ᵐ w ∂μ, w ∈ completed c a n → w ∈ spatial a n ∪ late c n := by
    filter_upwards [ae_steps] with w hw
    intro h
    obtain ⟨t,ht,hsafe⟩ := (rounds_iff_endsAt (by positivity) hrs hgap (count c n) 0 w hzero hw).mp h
    by_cases hc : cover n t w
    · exact Or.inl ⟨t,hc,hsafe⟩
    · exact Or.inr ⟨t,ht,hc⟩
  have transfer {A B C : Set Path} (h : ∀ᵐ w ∂μ, w ∈ A → w ∈ B ∪ C) :
      μ.real A ≤ μ.real B + μ.real C :=
    (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae h)).trans (measureReal_union_le _ _)
  exact ⟨transfer inc1,transfer inc2⟩

lemma late_limit {c : ℝ} (hc : 2/3<c) : Tendsto (fun n => μ.real (late c n)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _ => (0:ℝ)) tendsto_const_nhds (LateScale.late_limit hc) (fun _ => measureReal_nonneg)
  intro n; refine measureReal_mono ?_ (measure_ne_top μ _)
  rintro w ⟨t,ends,no⟩
  exact ⟨t,(WitnessTrip.passages_iff _ _ _ _).mpr ⟨t,le_rfl,ends⟩,no⟩

theorem limit (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (lower : ∀ c : ℝ, 0<c → c<2/3 → Tendsto (fun n => μ.real (early c (s n))) atTop (𝓝 0))
    (a : ℝ) (ha : 0<a) :
    Tendsto (fun n => μ.real (spatial a (s n))) atTop (𝓝 (Real.exp (-4/a))) := by
  let f := fun c : ℝ => Real.exp (-(6/a)*c)
  let center : ℝ := 2/3
  have value : f center = Real.exp (-4/a) := by unfold f center; congr 1; ring
  rw [← value, Metric.tendsto_nhds]
  intro ε hε
  have cont : ContinuousAt f center := by unfold f; fun_prop
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp cont (ε/3) (by linarith)
  let η := min (δ/2) (1/3)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have small : η < δ := (min_le_left _ _).trans_lt (by linarith)
  let lo := center-η
  let hi := center+η
  have lo0 : 0 < lo := by dsimp [lo,center]; linarith [show η ≤ 1/3 from min_le_right _ _]
  have loc : lo < center := by dsimp [lo]; linarith
  have hic : center < hi := by dsimp [hi]; linarith
  have clo := hh (x := lo) (by rw [Real.dist_eq]; simpa [lo,abs_of_pos hη] using small)
  have chi := hh (x := hi) (by rw [Real.dist_eq]; simpa [hi,abs_of_pos hη] using small)
  have hlo : Tendsto (fun n => μ.real (completed lo a (s n))) atTop (𝓝 (f lo)) := (origin_excursion_limit ha lo0).comp hs
  have hhi : Tendsto (fun n => μ.real (completed hi a (s n))) atTop (𝓝 (f hi)) := (origin_excursion_limit ha (lo0.trans (loc.trans hic))).comp hs
  have herr1 := Metric.tendsto_nhds.mp (lower lo lo0 loc) (ε/3) (by linarith)
  have herr2 := Metric.tendsto_nhds.mp ((late_limit hic).comp hs) (ε/3) (by linarith)
  filter_upwards [hs.eventually (spatial_sandwich ha lo), hs.eventually (spatial_sandwich ha hi),
    Metric.tendsto_nhds.mp hlo (ε/3) (by linarith), Metric.tendsto_nhds.mp hhi (ε/3) (by linarith),
    herr1,herr2] with n hl hu h1 h2 e1 e2
  change dist (μ.real (spatial a (s n))) (f center) < ε
  rw [Real.dist_eq, abs_lt] at h1 h2 e1 e2 clo chi ⊢
  simp only [Function.comp_apply] at e2
  constructor <;> linarith [hl.1,hu.2]

end
end SpatialSubsequence

namespace SpatialInterpolation
open Filter Real MeasureTheory Erdos1164 Erdos1165 PlanarExcursion AnnulusScale SpatialSubsequence WideIndex
open scoped Topology
noncomputable section

private lemma subset {i j : ℕ} {a b : ℝ} (ij : j ≤ i) (scale : a*L i^2  ≤  b*L j^2) :
    spatial a i ⊆ spatial b j := by
  have outer : radius a i  ≤  radius b j := by
    unfold radius
    exact_mod_cast Nat.floor_mono (Real.exp_le_exp.mpr (by nlinarith : a/2*L i^2  ≤  b/2*L j^2))
  have pos : 0  ≤  radius a i := Nat.cast_nonneg _
  have inner : openDisc j ⊆ openDisc i := by
    intro z hz
    exact lt_of_lt_of_le hz (pow_le_pow_left₀ (Int.natCast_nonneg _) (by exact_mod_cast ij : (j:ℤ)  ≤  i) 2)
  rintro w ⟨t,c,s⟩
  exact ⟨t,fun z hz => c z (inner hz),fun k hk => lt_of_lt_of_le (s k hk) (pow_le_pow_left₀ pos outer 2)⟩

private lemma log_mono {i j : ℕ} (h : i ≤ j) (hi : 1 ≤ i) : L i ≤ L j :=
  Real.log_le_log (by exact_mod_cast (show 0 < i by omega)) (by exact_mod_cast h)

lemma sandwich {lo a hi : ℝ} (lp : 0 < lo) (la : lo < a) (ah : a < hi) :
    ∀ᶠ m : ℕ in atTop, spatial lo (size (index m+1)) ⊆ spatial a m ∧
      spatial a m ⊆ spatial hi (size (index m)) := by
  let ratioSeq := fun k => L (size (k+1))/L (size k)
  have lim : Tendsto (fun k => ratioSeq k^2) atTop (𝓝 1) := by simpa [ratioSeq,AnnulusScale.L,BranchScaling.L] using WideIndex.ratio.pow 2
  have h₁ := ((tendsto_const_nhds (x:=lo)).mul lim).eventually (gt_mem_nhds (by simpa using la : lo*1 < a))
  have h₂ := ((tendsto_const_nhds (x:=a)).mul lim).eventually (gt_mem_nhds (by simpa using ah : a*1 < hi))
  filter_upwards [bounds,index_top.eventually h₁,index_top.eventually h₂] with m hm r₁ r₂
  let i := size (index m)
  let j := size (index m+1)
  have im : i ≤ m := hm.1
  have mj : m ≤ j := hm.2.le
  have ip : 1 < i := by dsimp [i]; linarith [WideScreenGrid.size_ge 0 (index m)]
  have lpos : 0 < L i := Real.log_pos (by exact_mod_cast ip)
  have lm := log_mono im ip.le
  have lj := log_mono mj (ip.le.trans im)
  change lo*(L j/L i)^2  <  a at r₁
  change a*(L j/L i)^2  <  hi at r₂
  rw [div_pow,←mul_div_assoc,div_lt_iff₀ (sq_pos_of_pos lpos)] at r₁ r₂
  have ap := lp.trans la
  exact ⟨subset mj (r₁.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpos.le lm 2) ap.le)),
    subset im ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (lpos.le.trans lm) lj 2) ap.le).trans r₂.le)⟩

theorem extend (grid : ∀ u : ℝ, 0 < u → Tendsto (fun n => μ.real (spatial u (size n))) atTop (𝓝 (exp (-4/u))))
    (a : ℝ) (ha : 0 < a) : Tendsto (fun m => μ.real (spatial a m)) atTop (𝓝 (exp (-4/a))) := by
  let f := fun u : ℝ => exp (-4/u)
  have cont : ContinuousAt f a := by unfold f; fun_prop (disch:=exact ha.ne')
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,dp,hδ⟩ := Metric.continuousAt_iff.mp cont (ε/2) (by linarith)
  let η := min (δ/2) (a/2)
  have ep : 0 < η := lt_min (by linarith) (by linarith)
  have small : η < δ := (min_le_left _ _).trans_lt (by linarith)
  let lo := a-η
  let hi := a+η
  have lp : 0 < lo := by dsimp [lo]; linarith [show η ≤ a/2 from min_le_right _ _]
  have la : lo < a := by dsimp [lo]; linarith
  have ah : a < hi := by dsimp [hi]; linarith
  have left := hδ (x:=lo) (by rw [Real.dist_eq]; simpa [lo,abs_of_pos ep] using small)
  have right := hδ (x:=hi) (by rw [Real.dist_eq]; simpa [hi,abs_of_pos ep] using small)
  have l : Tendsto (fun m => μ.real (spatial lo (size (index m+1)))) atTop (𝓝 (f lo)) := (grid lo lp).comp next_top
  have r : Tendsto (fun m => μ.real (spatial hi (size (index m)))) atTop (𝓝 (f hi)) := (grid hi (ha.trans ah)).comp index_top
  filter_upwards [sandwich lp la ah,Metric.tendsto_nhds.mp l (ε/2) (by linarith),
    Metric.tendsto_nhds.mp r (ε/2) (by linarith)] with m inc hl hr
  have low := measureReal_mono (μ:=μ) inc.1 (measure_ne_top μ _)
  have high := measureReal_mono (μ:=μ) inc.2 (measure_ne_top μ _)
  change dist (μ.real (spatial a m)) (f a)  <  ε
  rw [Real.dist_eq,abs_lt] at left right hl hr ⊢
  constructor  <;> linarith

end
end SpatialInterpolation

namespace FirstStation
open Filter Set MeasureTheory PlanarExcursion
open scoped ENNReal
noncomputable section

structure Station where
  inside : Site → Prop
  ready : Site → Prop

def label (p : Station) (z : Site) (i : ℕ × Site) : Set (Fin i.1 → Site) :=
  {v | p.inside i.2 ∧ p.ready i.2 ∧ S z i.1 (PlanarExcursion.extend v)=i.2 ∧
    ∀ t < i.1, ¬p.inside (S z t (PlanarExcursion.extend v))}

lemma label_iff (p : Station) (z : Site) (i : ℕ × Site) (w : Path) :
    w∈WalkRestart.past i.1 ⁻¹' label p z i ↔ p.inside i.2 ∧ p.ready i.2 ∧ S z i.1 w=i.2 ∧ ∀ t < i.1, ¬p.inside (S z t w) := by
  change (_ ∧ _ ∧ _ ∧ _) ↔ _
  rw [prefix_position z w le_rfl]
  constructor <;> rintro ⟨a,b,c,d⟩ <;> refine ⟨a,b,c,fun t ht => ?_⟩
  · simpa only [prefix_position z w ht.le] using d t ht
  · rw [prefix_position z w ht.le]; exact d t ht

lemma disjoint (p : Station) (z : Site) : Pairwise (fun i l : ℕ × Site => Disjoint
    (WalkRestart.past i.1 ⁻¹' label p z i) (WalkRestart.past l.1 ⁻¹' label p z l)) := by
  intro i l ne; apply Set.disjoint_left.mpr; intro w a b
  obtain ⟨c,_,e,h⟩ := (label_iff _ _ _ _).mp a
  obtain ⟨c',_,e',h'⟩ := (label_iff _ _ _ _).mp b
  rcases lt_trichotomy i.1 l.1 with lt|eq|gt
  · exact h' _ lt (e ▸ c)
  · exact ne (Prod.ext eq (e.symm.trans ((congrArg (fun t => S z t w) eq).trans e')))
  · exact h _ gt (e' ▸ c')

def pick (p q : Station) (b : Bool) := if b then p else q

abbrev Index := Bool × (ℕ × Site)

def race (p q : Station) (z : Site) (i : Index) : Set (Fin i.2.1 → Site) :=
  label (pick p q i.1) z i.2 ∩ {v | ∀ t ≤ i.2.1, ¬(pick p q (!i.1)).inside (S z t (PlanarExcursion.extend v))}

lemma race_iff (p q : Station) (z : Site) (i : Index) (w : Path) :
    w∈WalkRestart.past i.2.1 ⁻¹' race p q z i ↔ w∈WalkRestart.past i.2.1 ⁻¹' label (pick p q i.1) z i.2 ∧
      ∀ t ≤ i.2.1, ¬(pick p q (!i.1)).inside (S z t w) := by
  constructor <;> rintro ⟨a,b⟩ <;> refine ⟨a,fun t ht => ?_⟩
  · simpa only [prefix_position z w ht] using b t ht
  · rw [prefix_position z w ht]; exact b t ht

lemma race_disjoint (p q : Station) (z : Site) : Pairwise (fun i j : Index => Disjoint
    (WalkRestart.past i.2.1 ⁻¹' race p q z i) (WalkRestart.past j.2.1 ⁻¹' race p q z j)) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ ne
  apply Set.disjoint_left.mpr; intro w wa wb
  obtain ⟨a,ex⟩ := (race_iff _ _ _ _ _).mp wa
  obtain ⟨a',ex'⟩ := (race_iff _ _ _ _ _).mp wb
  by_cases same : b=c
  · subst c
    exact Set.disjoint_left.mp (disjoint (pick p q b) z (show i≠j from fun e => ne (congrArg (Prod.mk b) e))) a a'
  · have rev : (!b)=c := by cases b <;> cases c <;> simp_all
    have rev' : (!c)=b := by cases b <;> cases c <;> simp_all
    obtain ⟨ca,_,ea,_⟩ := (label_iff _ _ _ _).mp a
    obtain ⟨cb,_,eb,_⟩ := (label_iff _ _ _ _).mp a'
    change S z i.1 w=i.2 at ea
    change S z j.1 w=j.2 at eb
    rcases le_total i.1 j.1 with ij|ji
    · have x := ex' i.1 ij
      change ¬(pick p q (!c)).inside (S z i.1 w) at x
      rw [rev',ea] at x; exact x ca
    · have x := ex j.1 ji
      change ¬(pick p q (!b)).inside (S z j.1 w) at x
      rw [rev,eb] at x; exact x cb

lemma suffix (p : Station) (z : Site) (i : ℕ × Site) (w : Path) (hw : w∈WalkRestart.past i.1 ⁻¹' label p z i)
    (t : ℕ) (le : t ≤ i.1) : WalkRestart.future t w ∈ WalkRestart.past (i.1-t) ⁻¹' label p (S z t w) (i.1-t,i.2) := by
  obtain ⟨a,b,e,pre⟩ := (label_iff _ _ _ _).mp hw
  apply (label_iff _ _ _ _).mpr
  refine ⟨a,b,?_,?_⟩
  · change S (S z t w) (i.1-t) (WalkRestart.future t w)=i.2
    rw [←restart,Nat.add_sub_of_le le]; exact e
  · intro u hu
    change ¬p.inside (S (S z t w) u (WalkRestart.future t w))
    rw [←restart]; exact pre _ (by change u < i.1-t at hu; omega)

lemma future_add (a b : ℕ) (w : Path) : WalkRestart.future b (WalkRestart.future a w)=WalkRestart.future (a+b) w := by
  funext i; simp [WalkRestart.future,Nat.add_assoc]

end
end FirstStation

namespace StationJobs
open Filter Set MeasureTheory PlanarExcursion FirstStation
open scoped ENNReal
noncomputable section

structure Job (p : Station) where
  body : Site → ReturnKernel.Kernel
  weight : ℝ≥0∞
  disjoint : ∀ z, Pairwise (fun i l : ℕ × Site => Disjoint (WalkRestart.past i.1 ⁻¹' body z i) (WalkRestart.past l.1 ⁻¹' body z l))
  mass : ∀ z, p.ready z → (∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' body z i)) ≤ weight
  finish : ∀ z (i : ℕ × Site) (w : Path), w∈WalkRestart.past i.1 ⁻¹' body z i → S z i.1 w=i.2

def quiet {p : Station} (g : Job p) (q : Station) := ∀ z, p.ready z → ∀ (i : ℕ × Site) (w : Path),
  w∈WalkRestart.past i.1 ⁻¹' g.body z i → ∀ t ≤ i.1, ¬q.inside (S z t w)

def run (p : Station) : List (Job p) → Site → Set Path
  | [],_ => univ
  | g::gs,z => ReturnKernel.bind (FirstStation.label p z) (fun y => ReturnKernel.bind (g.body y) (run p gs))

def weight {p : Station} (gs : List (Job p)) := (gs.map Job.weight).prod

lemma measurable (p : Station) (gs : List (Job p)) (z : Site) : MeasurableSet (run p gs z) := by
  induction gs generalizing z with
  | nil => exact MeasurableSet.univ
  | cons g gs ih => exact ReturnKernel.measurable _ _ (fun y => ReturnKernel.measurable _ _ ih)

lemma bind_upper {ι : Type} [Countable ι] (t : ι → ℕ) (F : (i : ι) → Set (Fin (t i) → Site)) (A : ι → Set Path)
    (d : Pairwise (fun i l => Disjoint (WalkRestart.past (t i) ⁻¹' F i) (WalkRestart.past (t l) ⁻¹' F l)))
    (m : ∀ i, MeasurableSet (A i)) (p q : ℝ≥0∞) (mass : (∑' i, μ (WalkRestart.past (t i) ⁻¹' F i)) ≤ p)
    (tails : ∀ i, F i ≠ ∅ → μ (A i) ≤ q) :
    μ (⋃ i, WalkRestart.past (t i) ⁻¹' F i ∩ WalkRestart.future (t i) ⁻¹' A i) ≤ p*q := by
  have b := (WalkRestart.after_stopping_bounds stepLaw t F A (fun i => (Set.to_countable _).measurableSet) m d 0 q (by
    intro i hi; exact ⟨bot_le,tails i hi⟩)).2
  exact b.trans (mul_le_mul_of_nonneg_right mass bot_le)

lemma subprob {ι : Type} [Countable ι] (t : ι → ℕ) (F : (i : ι) → Set (Fin (t i) → Site))
    (d : Pairwise (fun i l => Disjoint (WalkRestart.past (t i) ⁻¹' F i) (WalkRestart.past (t l) ⁻¹' F l))) :
    (∑' i, μ (WalkRestart.past (t i) ⁻¹' F i)) ≤ 1 := by
  rw [←measure_iUnion d (fun i => (Set.to_countable _).measurableSet.preimage (by unfold WalkRestart.past; fun_prop))]
  exact prob_le_one

lemma one (p : Station) (xs : List (Job p)) (z : Site) : μ (run p xs z) ≤ weight xs := by
  induction xs generalizing z with
  | nil => simp [run,weight]
  | cons g gs ih =>
    apply (bind_upper Prod.fst (FirstStation.label p z) (fun y => ReturnKernel.bind (g.body y.2) (run p gs))
      (FirstStation.disjoint p z) (fun _ => ReturnKernel.measurable _ _ (measurable p gs)) 1 (g.weight*weight gs) (subprob _ _ (FirstStation.disjoint p z)) _).trans
    · simp [weight]
    intro i hi
    obtain ⟨v,hv⟩ := Set.nonempty_iff_ne_empty.mpr hi
    exact bind_upper Prod.fst (g.body i.2) (fun j => run p gs j.2) (g.disjoint _) (fun _ => measurable _ _ _) _ _ (g.mass _ hv.2.1) (fun _ _ => ih _)

lemma after_job (p q : Station) (g : Job p) (quiet : quiet g q) (C : Site → Set Path) (z : Site) (w : Path)
    (i j : ℕ × Site) (left : w∈WalkRestart.past i.1 ⁻¹' FirstStation.label p z i)
    (right : w∈WalkRestart.past j.1 ⁻¹' FirstStation.label q z j) (later : i.1 ≤ j.1)
    (qTail : WalkRestart.future j.1 w ∈ C j.2)
    (l : ℕ × Site) (body : WalkRestart.future i.1 w ∈ WalkRestart.past l.1 ⁻¹' g.body i.2 l) :
    WalkRestart.future l.1 (WalkRestart.future i.1 w) ∈ ReturnKernel.bind (FirstStation.label q l.2) C := by
  obtain ⟨_,ready,atI,_⟩ := (label_iff _ _ _ _).mp left
  obtain ⟨active,_,atJ,_⟩ := (label_iff _ _ _ _).mp right
  have atL := g.finish i.2 l (WalkRestart.future i.1 w) body
  have endAt : S z (i.1+l.1) w=l.2 := by rw [restart,atI,atL]
  have bd : i.1+l.1 ≤ j.1 := by
    by_contra! overlap
    have nope := quiet _ ready l _ body (j.1-i.1) (by omega)
    rw [←atI,←restart,Nat.add_sub_of_le later,atJ] at nope
    exact nope active
  rw [future_add]
  have suf := suffix q z j w right (i.1+l.1) bd
  rw [endAt] at suf
  refine Set.mem_iUnion.mpr ⟨(j.1-(i.1+l.1),j.2),suf,?_⟩
  change WalkRestart.future (j.1-(i.1+l.1)) (WalkRestart.future (i.1+l.1) w) ∈ C j.2
  rw [future_add,Nat.add_sub_of_le bd]; exact qTail

end
end StationJobs

namespace JobStreams
open Set MeasureTheory PlanarExcursion FirstStation StationJobs
open scoped ENNReal
noncomputable section

structure Task where
  region : Station
  job : Job region

def blank : Task where
  region := ⟨fun _ => False,fun _ => False⟩
  job := {
    body := fun _ _ => ∅
    weight := 1
    disjoint := by simp [Pairwise]
    mass := by simp
    finish := by simp }

def front (items : List Task) := items.headD blank

def paths : List Task → Site → Set Path
  | [], _ => univ
  | h::t,z => ReturnKernel.bind (FirstStation.label h.region z) (fun y => ReturnKernel.bind (h.job.body y) (paths t))

lemma meas (xs : List Task) (z : Site) : MeasurableSet (paths xs z) := by
  induction xs generalizing z with
  | nil => exact MeasurableSet.univ
  | cons h t ih => exact ReturnKernel.measurable _ _ (fun _ => ReturnKernel.measurable _ _ ih)

def cost (xs : List Task) := (xs.map (fun h => h.job.weight)).prod

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Queues (ι : Type*) := ι → List Task

def all (Q : Queues ι) (z : Site) := ⋂ a, paths (Q a) z

lemma meas_all (Q : Queues ι) (z : Site) : MeasurableSet (all Q z) := MeasurableSet.iInter fun i => meas _ _

def pop (Q : Queues ι) (a : ι) := Function.update Q a (Q a).tail

def active (Q : Queues ι) := Finset.univ.filter fun i => (Q i).isEmpty=false

lemma active_iff (Q : Queues ι) (i : ι) : i∈active Q ↔ Q i ≠ [] := by simp [active,List.isEmpty_eq_false_iff]

def region (Q : Queues ι) (i : ι) := (front (Q i)).region

abbrev Index (ι : Type*) := ι × ℕ × Site

def race (Q : Queues ι) (z : Site) (i : Index ι) : Set (Fin i.2.1 → Site) :=
  FirstStation.label (region Q i.1) z i.2 ∩ {v | ∀ k, k≠i.1 → ∀ t ≤ i.2.1, ¬(region Q k).inside (S z t (extend v))}

lemma race_iff (Q : Queues ι) (z : Site) (i : Index ι) (w : Path) :
    w∈WalkRestart.past i.2.1 ⁻¹' race Q z i ↔ w∈WalkRestart.past i.2.1 ⁻¹' FirstStation.label (region Q i.1) z i.2 ∧
      ∀ k, k≠i.1 → ∀ t ≤ i.2.1, ¬(region Q k).inside (S z t w) := by
  constructor <;> rintro ⟨a,b⟩ <;> refine ⟨a,fun k hk t ht => ?_⟩
  · simpa only [prefix_position z w ht] using b k hk t ht
  · rw [prefix_position z w ht]; exact b k hk t ht

lemma race_disjoint (Q : Queues ι) (z : Site) : Pairwise (fun i j : Index ι => Disjoint
    (WalkRestart.past i.2.1 ⁻¹' race Q z i) (WalkRestart.past j.2.1 ⁻¹' race Q z j)) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ ne
  apply Set.disjoint_left.mpr; intro w wa wb
  obtain ⟨a,ex⟩ := (race_iff _ _ _ _).mp wa
  obtain ⟨a',ex'⟩ := (race_iff _ _ _ _).mp wb
  by_cases same : b=c
  · subst c
    exact Set.disjoint_left.mp (FirstStation.disjoint (region Q b) z (show i≠j from fun e => ne (congrArg (Prod.mk b) e))) a a'
  · obtain ⟨ca,_,ea,_⟩ := (label_iff _ _ _ _).mp a
    obtain ⟨cb,_,eb,_⟩ := (label_iff _ _ _ _).mp a'
    rcases le_total i.1 j.1 with ij|ji
    · exact ex' b same i.1 ij (ea ▸ ca)
    · exact ex c (Ne.symm same) j.1 ji (eb ▸ cb)

end
end JobStreams

namespace StreamStep
open Set MeasureTheory PlanarExcursion FirstStation StationJobs JobStreams
open scoped ENNReal
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def compatible (Q : Queues ι) := ∀ i k, i≠k → ∀ g∈Q i, ∀ h∈Q k,
  quiet g.job h.region ∧ ∀ z, g.region.inside z → ¬ h.region.inside z

lemma pop_ok (Q : Queues ι) (h : compatible Q) (i : ι) : compatible (pop Q i) := by
  have sub (k : ι) {g} (hg : g∈pop Q i k) : g∈Q k := by
    by_cases eq : k=i
    · subst k; simp only [pop,Function.update_self] at hg; exact List.mem_of_mem_tail hg
    · simpa [pop,Function.update_of_ne eq] using hg
  intro a b ne g hg k hk
  exact h a b ne g (sub a hg) k (sub b hk)

def next (Q : Queues ι) (i : JobStreams.Index ι) := ReturnKernel.bind ((front (Q i.1)).job.body i.2.2) (JobStreams.all (pop Q i.1))

private def suffix (Q : Queues ι) (k : ι) (z : Site) := ReturnKernel.bind ((front (Q k)).job.body z) (paths (Q k).tail)

private lemma observe (Q : Queues ι) (w : Path) (z : Site) (a : w ∈ JobStreams.all Q z) (k : ι) (hk : k∈active Q) :
    ∃ i : ℕ × Site, w∈WalkRestart.past i.1 ⁻¹' FirstStation.label (region Q k) z i ∧ WalkRestart.future i.1 w∈suffix Q k i.2 := by
  have b := Set.mem_iInter.mp a k
  cases eq : Q k with
  | nil => exact ((active_iff _ _).mp hk eq).elim
  | cons g xs =>
    rw [eq] at b; obtain ⟨i,rec,rest⟩ := Set.mem_iUnion.mp b
    exact ⟨i,by simpa [region,front,eq] using rec,by unfold suffix; rw [eq]; exact rest⟩

private lemma front_mem (Q : Queues ι) {k : ι} (h : k∈active Q) : front (Q k)∈Q k := by
  cases eq : Q k with
  | nil => exact ((active_iff _ _).mp h eq).elim
  | cons g xs => simp [front]

theorem first (Q : Queues ι) (ok : compatible Q) (ne : (active Q).Nonempty) (z : Site) :
    JobStreams.all Q z ⊆ ⋃ i : JobStreams.Index ι, WalkRestart.past i.2.1 ⁻¹' JobStreams.race Q z i ∩
      WalkRestart.future i.2.1 ⁻¹' next Q i := by
  classical
  intro w hw
  let cutoff (k : ι) := if h : k∈active Q then (observe Q w z hw k h).choose else (0,0)
  have observed (k : ι) (h : k∈active Q) :
      w∈WalkRestart.past (cutoff k).1 ⁻¹' FirstStation.label (region Q k) z (cutoff k) ∧
      WalkRestart.future (cutoff k).1 w∈suffix Q k (cutoff k).2 := by
    have e : cutoff k=(observe Q w z hw k h).choose := dif_pos h
    rw [e]; exact (observe Q w z hw k h).choose_spec
  obtain ⟨a,ha,first⟩ := (active Q).exists_min_image (fun i => (cutoff i).1) ne
  have ⟨rec,rest⟩ := observed a ha
  have ⟨entered,ready,atA,_⟩ := (label_iff _ _ _ _).mp rec
  have comp (k : ι) (hk : k∈active Q) (ne : k≠a) := ok a k (Ne.symm ne) _ (front_mem Q ha) _ (front_mem Q hk)
  have strict (k : ι) (hk : k∈active Q) (ne : k≠a) : (cutoff a).1 < (cutoff k).1 := by
    apply lt_of_le_of_ne (first k hk)
    intro eq
    obtain ⟨entered',_,atK,_⟩ := (label_iff _ _ _ _).mp (observed k hk).1
    have same := atA.symm.trans ((congrArg (fun t => S z t w) eq).trans atK)
    exact (comp k hk ne).2 _ entered (same ▸ entered')
  refine Set.mem_iUnion.mpr ⟨(a,cutoff a),(JobStreams.race_iff Q z (a,cutoff a) w).mpr ⟨rec,?_⟩,?_⟩
  · intro k ne t ht
    by_cases hk : k∈active Q
    · exact ((label_iff _ _ _ _).mp (observed k hk).1).2.2.2 _ (lt_of_le_of_lt ht (strict k hk ne))
    · have eq : Q k=[] := by simpa [active_iff] using hk
      simp [region,front,eq,blank]
  · obtain ⟨i,body,remaining⟩ := Set.mem_iUnion.mp rest
    refine Set.mem_iUnion.mpr ⟨i,body,Set.mem_iInter.mpr ?_⟩
    intro k
    by_cases same : k=a
    · subst k; simpa [pop] using remaining
    · rw [show pop Q a k=Q k from Function.update_of_ne same ..]
      by_cases hk : k∈active Q
      · obtain ⟨rk,tail⟩ := observed k hk
        have kept := after_job (region Q a) (region Q k) (front (Q a)).job (comp k hk same).1 (suffix Q k)
          z w (cutoff a) (cutoff k) rec rk (first k hk) tail i body
        cases eq : Q k with
        | nil => exact ((active_iff _ _).mp hk eq).elim
        | cons g xs =>
          have su : suffix Q k = fun y => ReturnKernel.bind (g.job.body y) (paths xs) := by funext y; unfold suffix; rw [eq]; rfl
          rw [su] at kept; simpa [paths,region,front,eq] using kept
      · have eq : Q k=[] := by simpa [active_iff] using hk
        simp [eq,paths]

end
end StreamStep

namespace ManyStations
open Set MeasureTheory PlanarExcursion StationJobs JobStreams StreamStep
open scoped ENNReal
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def work (Q : Queues ι) := ∑ i, (Q i).length
def total (Q : Queues ι) := ∏ i, cost (Q i)

private lemma less (Q : Queues ι) {i : ι} (hi : i∈active Q) : work (pop Q i)<work Q := by
  classical
  unfold work
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),←Finset.sum_erase_add _ (fun k => (Q k).length) (Finset.mem_univ i)]
  have e : (∑ k ∈ Finset.univ.erase i, (pop Q i k).length) = ∑ k ∈ Finset.univ.erase i, (Q k).length :=
    Finset.sum_congr rfl fun k hk => by rw [pop,Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [e,pop,Function.update_self,List.length_tail]
  have pos := List.length_pos_iff.mpr ((active_iff _ _).mp hi)
  omega

private lemma restore (Q : Queues ι) {i : ι} (hi : i∈active Q) :
    (front (Q i)).job.weight*total (pop Q i)=total Q := by
  classical
  unfold total
  rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i),←Finset.prod_erase_mul _ (fun k => cost (Q k)) (Finset.mem_univ i)]
  have e : (∏ k ∈ Finset.univ.erase i, cost (pop Q i k)) = ∏ k ∈ Finset.univ.erase i, cost (Q k) :=
    Finset.prod_congr rfl fun k hk => by rw [pop,Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [e,pop,Function.update_self]
  cases eq : Q i with
  | nil => exact ((active_iff _ _).mp hi eq).elim
  | cons g xs => simp only [front,List.headD_cons,List.tail_cons,cost,List.map_cons,List.prod_cons]; ac_rfl

theorem product_bound (Q : Queues ι) (ok : compatible Q) (z : Site) : μ (JobStreams.all Q z) ≤ total Q := by
  classical
  induction eqCount : work Q using Nat.strong_induction_on generalizing Q z with
  | h count ih =>
    by_cases ne : (active Q).Nonempty
    · let N := StreamStep.next Q
      have m (i : JobStreams.Index ι) : MeasurableSet (N i) := ReturnKernel.measurable _ _ (meas_all _)
      have bd (i : JobStreams.Index ι) (hi : JobStreams.race Q z i ≠ ∅) : μ (N i) ≤ total Q := by
        obtain ⟨v,mem⟩ := Set.nonempty_iff_ne_empty.mpr hi
        have ⟨inside,ready,_,_⟩ := mem.1
        have activeI : i.1∈active Q := by
          apply (active_iff _ _).mpr; intro e
          change (front (Q i.1)).region.inside i.2.2 at inside
          simpa [front,e,blank] using inside
        have smaller : work (pop Q i.1)<count := (less Q activeI).trans_eq eqCount
        let g := (front (Q i.1)).job
        apply (bind_upper Prod.fst (g.body i.2.2) (fun k => JobStreams.all (pop Q i.1) k.2) (g.disjoint _) (fun _ => meas_all _ _)
          g.weight (total (pop Q i.1)) (g.mass _ ready) (fun _ _ => ih _ smaller _ (pop_ok _ ok _) _ rfl)).trans_eq
        exact restore Q activeI
      have dis := JobStreams.race_disjoint Q z
      have u := bind_upper (fun i : JobStreams.Index ι => i.2.1) (JobStreams.race Q z) N dis m 1 (total Q) (subprob _ _ dis) bd
      exact (measure_mono (StreamStep.first Q ok ne z)).trans (by simpa using u)
    · have nil (i : ι) : Q i=[] := by by_contra h; exact ne ⟨i,(active_iff _ _).mpr h⟩
      simpa [total,nil,cost] using (show μ (JobStreams.all Q z)≤1 from prob_le_one)

end
end ManyStations

namespace StoppedWord
open Set MeasureTheory PlanarExcursion RadialMarks LadderRoutes ReflectedLevels ReflectedWords
noncomputable section

def done {B : ℝ} (hB : 4≤B) (cap : ℕ) : ℕ → List Bool → Site → Path → ℕ × Site → Prop
  | _,[],z,_,i => i=(0,z)
  | j,b::bs,z,w,i => ∃ l : ℕ × Site, w∈WalkRestart.past l.1 ⁻¹' record hB cap j b z l ∧
      ∃ k, done hB cap (move j b) bs l.2 (WalkRestart.future l.1 w) (k,i.2) ∧ i.1=l.1+k

lemma iff_event {B : ℝ} (hB : 4≤B) (cap j : ℕ) (bs : List Bool) (z : Site) (w : Path) :
    w∈ReflectedWords.event hB cap j bs z ↔ ∃ i, done hB cap j bs z w i := by
  induction bs generalizing j z w with
  | nil => exact ⟨fun _ => ⟨(0,z),rfl⟩,fun _ => trivial⟩
  | cons b bs ih =>
    constructor
    · intro h
      obtain ⟨i,now,later⟩ := Set.mem_iUnion.mp h
      obtain ⟨k,hk⟩ := (ih _ _ _).mp later
      exact ⟨(i.1+k.1,k.2),i,now,k.1,hk,rfl⟩
    · rintro ⟨i,l,now,k,rest,_⟩
      exact Set.mem_iUnion.mpr ⟨l,now,(ih _ _ _).mpr ⟨(k,i.2),rest⟩⟩

private lemma unique_step {B : ℝ} (hB : 4≤B) (cap j : ℕ) (b : Bool) (z : Site) (w : Path) {i l : ℕ × Site}
    (a : w∈WalkRestart.past i.1 ⁻¹' record hB cap j b z i) (v : w∈WalkRestart.past l.1 ⁻¹' record hB cap j b z l) : i=l := by
  by_contra ne
  have sep := (ReflectedLevels.kernel hB cap).disj (j,z) (show (b,i)≠(b,l) from fun e => ne (Prod.mk.inj e).2)
  exact Set.disjoint_left.mp sep a v

lemma unique {B : ℝ} (hB : 4≤B) (cap j : ℕ) (bs : List Bool) (z : Site) (w : Path) {i l : ℕ × Site}
    (a : done hB cap j bs z w i) (b : done hB cap j bs z w l) : i=l := by
  induction bs generalizing j z w i l with
  | nil => exact a.trans b.symm
  | cons g bs ih =>
    obtain ⟨p,e,k,r,h⟩ := a
    obtain ⟨q,e',d,r',h'⟩ := b
    obtain rfl := unique_step hB cap j g z w e e'
    have t := ih _ _ _ r r'
    exact Prod.ext (by rw [h,h',show k=d from (Prod.mk.inj t).1]) (Prod.mk.inj t).2

lemma congr {B : ℝ} (hB : 4≤B) (cap j : ℕ) (bs : List Bool) (z : Site) {v w : Path} (i : ℕ × Site)
    (same : WalkRestart.past i.1 v=WalkRestart.past i.1 w)
    (hw : done hB cap j bs z v i) : done hB cap j bs z w i := by
  induction bs generalizing j z i v w with
  | nil => exact hw
  | cons b bs ih =>
    obtain ⟨l,hit,k,tail,eq⟩ := hw
    have p : WalkRestart.past l.1 v=WalkRestart.past l.1 w := by funext d; exact congrFun same ⟨d.val,by have := d.isLt; omega⟩
    have u : WalkRestart.past k (WalkRestart.future l.1 v)=WalkRestart.past k (WalkRestart.future l.1 w) := by
      funext d; exact congrFun same ⟨l.1+d.val,by have := d.isLt; omega⟩
    refine ⟨l,?_,k,ih _ _ _ u tail,eq⟩
    exact (show WalkRestart.past l.1 w ∈ record hB cap j b z l from p ▸ hit)

lemma endpoint {B : ℝ} (hB : 4≤B) (cap j : ℕ) (bs : List Bool) (z : Site) (w : Path) (i : ℕ × Site)
    (hw : done hB cap j bs z w i) : S z i.1 w=i.2 := by
  induction bs generalizing j z w i with
  | nil =>
    change i=(0,z) at hw; subst i; simp [S,Erdos1165.position_zero]
  | cons b bs ih =>
    obtain ⟨l,now,k,rest,h⟩ := hw
    have eq : S z l.1 w=l.2 := by
      by_cases same : j=cap
      · cases b with
        | false => simp [record,same] at now
        | true =>
          have r : w∈WalkRestart.past l.1 ⁻¹' InwardReturn.label (FactorialLadder.radius B (j+1)) z l := by simpa [record,same] using now
          exact (InwardReturn.label_iff.mp r).2.1
      · have r : w∈WalkRestart.past l.1 ⁻¹' LevelTrace.label (FactorialLadder.hop B hB (j+1) (by omega) b) z l := by simpa [record,same] using now
        exact (LevelTrace.label_iff.mp r).2.1
    rw [h,restart,eq]; exact ih _ _ _ _ rest

def label {B : ℝ} (hB : 4≤B) (cap j : ℕ) (bs : List Bool) (x z : Site) (i : ℕ × Site) : Set (Fin i.1 → Site) :=
  {v | done hB cap j bs (z-x) (PlanarExcursion.extend v) (i.1,i.2-x)}

lemma label_iff {B : ℝ} (hB : 4≤B) (cap j : ℕ) (bs : List Bool) (x z : Site) (i : ℕ × Site) (w : Path) :
    w∈WalkRestart.past i.1 ⁻¹' label hB cap j bs x z i ↔ done hB cap j bs (z-x) w (i.1,i.2-x) := by
  have eq : WalkRestart.past i.1 (PlanarExcursion.extend (WalkRestart.past i.1 w))=WalkRestart.past i.1 w := by
    funext d; simp [WalkRestart.past,PlanarExcursion.extend,d.isLt]
  exact ⟨congr _ _ _ _ _ _ eq,congr _ _ _ _ _ _ eq.symm⟩

lemma disjoint {B : ℝ} (hB : 4≤B) (cap j : ℕ) (bs : List Bool) (x z : Site) : Pairwise (fun i l : ℕ × Site => Disjoint
    (WalkRestart.past i.1 ⁻¹' label hB cap j bs x z i) (WalkRestart.past l.1 ⁻¹' label hB cap j bs x z l)) := by
  intro i l ne; apply Set.disjoint_left.mpr; intro w a b
  have eq := unique hB cap j bs (z-x) w ((label_iff _ _ _ _ _ _ _ _).mp a) ((label_iff _ _ _ _ _ _ _ _).mp b)
  exact ne (Prod.ext (Prod.mk.inj eq).1 (sub_left_inj.mp (Prod.mk.inj eq).2))

theorem mass {B : ℝ} (hB : 4≤B) (cap j : ℕ) (bs : List Bool) (x z : Site) :
    (∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' label hB cap j bs x z i))= μ (ReflectedWords.event hB cap j bs (z-x)) := by
  rw [←measure_iUnion (disjoint hB cap j bs x z) (fun i => (Set.to_countable _).measurableSet.preimage (by unfold WalkRestart.past; fun_prop))]
  congr 1; ext w
  rw [iff_event,Set.mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩; exact ⟨_,(label_iff _ _ _ _ _ _ _ _).mp hi⟩
  · rintro ⟨⟨k,y⟩,h⟩
    refine ⟨(k,y+x),(label_iff _ _ _ _ _ _ _ _).mpr ?_⟩
    simpa using h

end
end StoppedWord

namespace BoundedBody
open Set MeasureTheory PlanarExcursion RadialMarks FactorialLadder LadderRoutes
open ReflectedLevels ReflectedWords RadialForests ForestWords ForestConcatenation ManyExcursions
open PointHitting (length)
noncomputable section

def below (cap : ℕ) : ℕ → List Bool → Prop
  | j,[] => j≤cap
  | j,b::bs => j<cap ∧ below cap (move j b) bs

lemma lift {r s : ℕ} (le : r ≤ s) (j : ℕ) (xs : List Bool) (h : below r j xs) : below s j xs := by
  induction xs generalizing j with
  | nil => exact Nat.le_trans h le
  | cons b bs ih => exact ⟨Nat.lt_of_lt_of_le h.1 le,ih _ h.2⟩

lemma append (cap j : ℕ) (xs ys : List Bool) (h : below cap j xs) (k : below cap (finish j xs) ys) :
    below cap j (xs++ys) := by
  induction xs generalizing j with
  | nil => exact k
  | cons b bs ih => exact ⟨h.1,ih _ h.2 k⟩

lemma finish_append (j : ℕ) (a b : List Bool) : finish j (a++b)=finish (finish j a) b := by
  induction a generalizing j with
  | nil => rfl
  | cons x xs ih => exact ih _

lemma loop {α : Type} (cap s : ℕ) (hs : s≤cap) (F : α → List Bool)
    (v : ∀ a, below cap s (F a) ∧ finish s (F a)=s) (xs : List α) :
    below cap s (xs.flatMap F) ∧ finish s (xs.flatMap F)=s := by
  induction xs with
  | nil => exact ⟨hs,rfl⟩
  | cons a xs ih =>
    exact ⟨append cap s _ _ (v a).1 (by rw [(v a).2]; exact ih.1),by rw [List.flatMap_cons,finish_append,(v a).2,ih.2]⟩

theorem tree (j : ℕ) (cs : List ℕ) (t : Tree cs) : below (cap j cs) (j+cs.length) (body cs t) ∧
    finish (j+cs.length) (body cs t)=cap j cs := by
  induction cs with
  | nil => exact ⟨⟨by dsimp [cap]; omega,Nat.le_refl (j+0+1)⟩,rfl⟩
  | cons k cs ih =>
    let s := j+cs.length+1
    have child (a : Tree cs) : below (s+1) s (code cs a) ∧ finish s (code cs a)=s := by
      have mv : move s true=j+cs.length := by simp [s,move]
      refine ⟨⟨by omega,?_⟩,?_⟩
      · rw [mv]; exact lift (Nat.le_succ s) _ _ (ih a).1
      · change finish (move s true) (body cs a)=s
        rw [mv]; exact (ih a).2
    have iter := loop (s+1) s (Nat.le_succ _) (code cs) child t
    change below (s+1) s (t.flatMap (code cs)++[false]) ∧ finish s (t.flatMap (code cs)++[false])=s+1
    exact ⟨append _ _ _ _ iter.1 (by rw [iter.2]; exact ⟨by omega,le_rfl⟩),by rw [finish_append,iter.2]; rfl⟩

lemma radius_mono {B : ℝ} (b : 0≤B) {i j : ℕ} (le : i≤j) : radius B i ≤ radius B j := by
  unfold radius
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.factorial_le le) _) b

theorem stays {B : ℝ} (hB : 4≤B) (cap j : ℕ) (bs : List Bool) (bd : below cap j bs) (safe : ReflectedWords.safe j bs)
    (z : Site) (hz : shell (start B j) z) (w : Path) (i : ℕ × Site) (rec : StoppedWord.done hB cap j bs z w i) :
    ∀ t ≤ i.1, length (S z t w) ≤ start B cap+1 := by
  induction bs generalizing j z w i with
  | nil =>
    change i=(0,z) at rec; subst i
    intro t ht; obtain rfl : t=0 := by change t≤0 at ht; omega
    simp only [S,Erdos1165.position_zero,add_zero]
    change j≤cap at bd
    have cmp : start B j ≤ start B cap := radius_mono (by linarith) (by omega : j+2≤cap+2)
    linarith [hz.2]
  | cons b bs ih =>
    obtain ⟨l,now,k,rest,eq⟩ := rec
    have jlt := bd.1
    have un : w∈WalkRestart.past l.1 ⁻¹' LevelTrace.label (hop B hB (j+1) (by omega) b) z l := by simpa [record,jlt.ne] using now
    obtain ⟨⟨_,pre⟩,endAt,_⟩ := LevelTrace.label_iff.mp un
    have nextZ := next_valid hB cap j b safe.1 z l (Set.nonempty_iff_ne_empty.mp ⟨_,now⟩)
    intro u hu; by_cases earlier : u < l.1
    · have p := (pre u earlier).2
      have cmp : radius B (j+1+2) ≤ start B cap := radius_mono (by linarith) (by omega : j+1+2≤cap+2)
      change length (S z u w) < radius B (j+1+2) at p; linarith
    · obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt earlier)
      subst u; rw [restart,endAt]
      exact ih _ bd.2 safe.2 _ nextZ _ _ rest a (by change a≤k; omega)

lemma split {B : ℝ} (hB : 4≤B) (cap j : ℕ) (a b : List Bool) (z : Site) (w : Path)
    (hw : w∈ReflectedWords.event hB cap j (a++b) z) :
    ∃ i : ℕ × Site, StoppedWord.done hB cap j a z w i ∧ WalkRestart.future i.1 w∈ReflectedWords.event hB cap (finish j a) b i.2 := by
  induction a generalizing j z w with
  | nil =>
    refine ⟨(0,z),rfl,?_⟩
    change WalkRestart.future 0 w ∈ ReflectedWords.event hB cap j b z
    rw [show WalkRestart.future 0 w=w by funext i; simp [WalkRestart.future]]; exact hw
  | cons bit bs ih =>
    obtain ⟨l,first,tail⟩ := Set.mem_iUnion.mp hw
    obtain ⟨i,rec,rest⟩ := ih _ _ _ tail
    refine ⟨(l.1+i.1,i.2),⟨l,first,i.1,rec,rfl⟩,?_⟩
    have eq : WalkRestart.future (l.1+i.1) w=WalkRestart.future i.1 (WalkRestart.future l.1 w) := by funext a; simp [WalkRestart.future,Nat.add_assoc]
    change WalkRestart.future (l.1+i.1) w ∈ _; rw [eq]; exact rest

end
end BoundedBody

namespace TwoStations
open Set MeasureTheory PlanarExcursion FirstStation StationJobs
open scoped ENNReal
noncomputable section

private def next (p q : Station) (g : Job p) (h : Job q) (xs : List (Job p)) (ys : List (Job q)) (i : FirstStation.Index) :=
  if i.1 then ReturnKernel.bind (g.body i.2.2) (fun z => run p xs z ∩ run q (h::ys) z)
  else ReturnKernel.bind (h.body i.2.2) (fun z => run p (g::xs) z ∩ run q ys z)

private lemma first (p q : Station) (g : Job p) (h : Job q) (xs : List (Job p)) (ys : List (Job q))
    (gp : quiet g q) (hq : quiet h p) (separate : ∀ z, p.inside z → ¬q.inside z) (z : Site) :
    run p (g::xs) z ∩ run q (h::ys) z ⊆ ⋃ i : FirstStation.Index, WalkRestart.past i.2.1 ⁻¹' race p q z i ∩
      WalkRestart.future i.2.1 ⁻¹' next p q g h xs ys i := by
  rintro w ⟨a,b⟩
  obtain ⟨i,pi,ri⟩ := Set.mem_iUnion.mp a
  obtain ⟨j,pj,rj⟩ := Set.mem_iUnion.mp b
  obtain ⟨piA,_,e,preI⟩ := (label_iff _ _ _ _).mp pi
  obtain ⟨pjA,_,e',preJ⟩ := (label_iff _ _ _ _).mp pj
  rcases lt_trichotomy i.1 j.1 with less | eq | more
  · refine Set.mem_iUnion.mpr ⟨(true,i),(race_iff p q z (true,i) w).mpr ⟨pi,fun t ht => preJ _ (lt_of_le_of_lt ht less)⟩,?_⟩
    obtain ⟨l,body,remaining⟩ := Set.mem_iUnion.mp ri
    exact Set.mem_iUnion.mpr ⟨l,body,remaining,after_job p q g gp (fun y => ReturnKernel.bind (h.body y) (run q ys)) z w i j pi pj less.le rj l body⟩
  · have same : i.2=j.2 := e.symm.trans ((congrArg (fun t => S z t w) eq).trans e')
    exact (separate i.2 piA (same ▸ pjA)).elim
  · refine Set.mem_iUnion.mpr ⟨(false,j),(race_iff p q z (false,j) w).mpr ⟨pj,fun t ht => preI _ (lt_of_le_of_lt ht more)⟩,?_⟩
    obtain ⟨l,body,remaining⟩ := Set.mem_iUnion.mp rj
    exact Set.mem_iUnion.mpr ⟨l,body,after_job q p h hq (fun y => ReturnKernel.bind (g.body y) (run p xs)) z w j i pj pi more.le ri l body,remaining⟩

theorem product_bound (p q : Station) (xs : List (Job p)) (ys : List (Job q))
    (left : ∀ g∈xs, quiet g q) (right : ∀ h∈ys, quiet h p) (separate : ∀ z, p.inside z → ¬q.inside z) (z : Site) :
    μ (run p xs z ∩ run q ys z) ≤ weight xs*weight ys := by
  induction xs generalizing ys z with
  | nil => simpa [run,weight] using one q ys z
  | cons g xs ih =>
    have gl := left g (by simp)
    have tailP : ∀ k∈xs, quiet k q := fun k hk => left k (List.mem_cons_of_mem _ hk)
    induction ys generalizing z with
    | nil => simpa [run,weight] using one p (g::xs) z
    | cons h ys inner =>
      have hr := right h (by simp)
      have tailQ : ∀ k∈ys, quiet k p := fun k hk => right k (List.mem_cons_of_mem _ hk)
      let N := next p q g h xs ys
      let L := weight (g::xs)*weight (h::ys)
      have m (i : FirstStation.Index) : MeasurableSet (N i) := by
        dsimp [N,next]; split <;> exact ReturnKernel.measurable _ _ (fun y => (measurable _ _ _).inter (measurable _ _ _))
      have bound (i : FirstStation.Index) (hi : race p q z i ≠ ∅) : μ (N i) ≤ L := by
        obtain ⟨v,mem⟩ := Set.nonempty_iff_ne_empty.mpr hi
        obtain ⟨_,ready,_,_⟩ := mem.1
        rcases i with ⟨b,i⟩
        cases b with
        | true =>
          change μ (ReturnKernel.bind (g.body i.2) (fun y => run p xs y ∩ run q (h::ys) y)) ≤ L
          apply (bind_upper Prod.fst (g.body i.2) _ (g.disjoint _) (fun _ => (measurable _ _ _).inter (measurable _ _ _)) _ _ (g.mass _ ready)
            (fun _ _ => ih (h::ys) tailP right _)).trans_eq
          simp only [L,weight,List.map_cons,List.prod_cons]; ac_rfl
        | false =>
          change μ (ReturnKernel.bind (h.body i.2) (fun y => run p (g::xs) y ∩ run q ys y)) ≤ L
          apply (bind_upper Prod.fst (h.body i.2) _ (h.disjoint _) (fun _ => (measurable _ _ _).inter (measurable _ _ _)) _ _ (h.mass _ ready)
            (fun _ _ => inner tailQ _)).trans_eq
          simp only [L,weight,List.map_cons,List.prod_cons]; ac_rfl
      have ub := bind_upper (fun i : FirstStation.Index => i.2.1) (race p q z) N (race_disjoint p q z) m 1 L (subprob _ _ (race_disjoint p q z)) bound
      exact (measure_mono (first p q g h xs ys gl hr separate z)).trans (by simpa [L,N] using ub)

end
end TwoStations

namespace ForestStation
open Set MeasureTheory PlanarExcursion RadialMarks FactorialLadder LadderRoutes ReflectedLevels ReflectedWords
open ForestWords RadialForests ForestConcatenation ManyExcursions FirstStation StationJobs
open PointHitting (length length_sub_le)
open scoped ENNReal
noncomputable section

def station (s : ℝ) (x : Site) : Station where
  inside z := length (z-x) ≤ s
  ready z := shell s (z-x)

lemma shift (z x : Site) (k : ℕ) (w : Path) : S (z-x) k w=S z k w-x := by unfold S; abel

lemma seek (s : ℝ) (z x : Site) (i : ℕ × Site) (w : Path)
    (h : w∈WalkRestart.past i.1 ⁻¹' InwardReturn.label s (z-x) i) :
    w∈WalkRestart.past i.1 ⁻¹' FirstStation.label (station s x) z (i.1,i.2+x) := by
  obtain ⟨⟨hit,pre⟩,endAt,near⟩ := InwardReturn.label_iff.mp h
  apply (FirstStation.label_iff _ _ _ _).mpr
  refine ⟨?_,?_,?_,?_⟩
  · change length (i.2+x-x) ≤ s; simpa [endAt] using hit
  · change shell s (i.2+x-x); simpa using near
  · change S z i.1 w=i.2+x; rw [shift] at endAt; exact sub_eq_iff_eq_add.mp endAt
  · intro t ht; change ¬ length (S z t w-x) ≤ s; rw [←shift]; exact (pre t ht).not_ge

def bodyWeight {B : ℝ} (hB : 4≤B) (j : ℕ) (cs : List ℕ) (t : Tree cs) : ℝ≥0∞ :=
  ENNReal.ofReal (1+err B)^(code cs t).length * ENNReal.ofReal (product (idealW hB (cap j cs)) (j+cs.length) (body cs t))

def job {B : ℝ} (hB : 4≤B) (j : ℕ) (cs : List ℕ) (x : Site) (t : Tree cs) : Job (station (start B (j+cs.length)) x) where
  body z := StoppedWord.label hB (cap j cs) (j+cs.length) (body cs t) x z
  weight := bodyWeight hB j cs t
  disjoint z := StoppedWord.disjoint _ _ _ _ _ _
  mass z h := by
    rw [StoppedWord.mass]
    have ev := Eval.tree (idealW hB (cap j cs)) j cs t
    have u := (finite_bounds hB (cap j cs) (j+cs.length) (body cs t) ev.allowed (z-x) h).2
    apply u.trans
    unfold bodyWeight
    apply mul_le_mul_of_nonneg_right _ bot_le
    apply pow_le_pow_right₀ _ (by simp [code])
    rw [←ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [err_nonneg hB])
  finish z i w h := by
    have e := StoppedWord.endpoint _ _ _ _ _ _ _ ((StoppedWord.label_iff _ _ _ _ _ _ _ _).mp h)
    change S (z-x) i.1 w=i.2-x at e; rw [shift] at e; exact sub_left_inj.mp e

lemma quiet_job {B : ℝ} (hB : 4≤B) (j : ℕ) (cs : List ℕ) (x : Site) (t : Tree cs) (q : Station)
    (sep : ∀ z, length (z-x) ≤ start B (cap j cs)+1 → ¬q.inside z) : quiet (job hB j cs x t) q := by
  intro z hz i w h a ha
  have observed :=  (StoppedWord.label_iff hB (cap j cs) (j+cs.length) (body cs t) x z i w).mp h
  have bd := (BoundedBody.tree j cs t).1
  have ok := (Eval.tree (idealW hB (cap j cs)) j cs t).allowed
  apply sep
  rw [←shift]; exact BoundedBody.stays hB _ _ _ bd ok (z-x) hz w _ observed a ha

theorem runs {B : ℝ} (hB : 4≤B) (j : ℕ) (cs : List ℕ) (f : List (Tree cs)) (x z : Site) (w : Path)
    (hw : w∈ReflectedWords.event hB (cap j cs) (cap j cs) (bits cs f) (z-x)) :
    w∈run (station (start B (j+cs.length)) x) (f.map (job hB j cs x)) z := by
  induction f generalizing z w with
  | nil => trivial
  | cons t ts ih =>
    let s := j+cs.length
    have eq : move (cap j cs) true=s := by simp [cap,move,s]
    change w∈ReflectedWords.event hB (cap j cs) (cap j cs) (true::(body cs t++bits cs ts)) (z-x) at hw
    obtain ⟨i,down,tail⟩ := Set.mem_iUnion.mp hw
    change w∈WalkRestart.past i.1 ⁻¹' record hB (cap j cs) (cap j cs) true (z-x) i at down
    have entry : w∈WalkRestart.past i.1 ⁻¹' InwardReturn.label (start B s) (z-x) i := by simpa [record,cap,start,s] using down
    have inside : WalkRestart.future i.1 w∈ReflectedWords.event hB (cap j cs) s (body cs t++bits cs ts) i.2 := by
      change WalkRestart.future i.1 w∈ReflectedWords.event hB (cap j cs) (move (cap j cs) true) _ _ at tail
      rwa [eq] at tail
    obtain ⟨l,bodyRec,rest⟩ := BoundedBody.split _ _ _ _ _ _ _ inside
    have last := (BoundedBody.tree j cs t).2
    rw [last] at rest
    refine Set.mem_iUnion.mpr ⟨(i.1,i.2+x),seek _ z x i w entry,Set.mem_iUnion.mpr ⟨(l.1,l.2+x),?_,?_⟩⟩
    · apply (StoppedWord.label_iff _ _ _ _ x (i.2+x) (l.1,l.2+x) (WalkRestart.future i.1 w)).mpr
      simpa using bodyRec
    · apply ih (l.2+x) _; simpa using rest

theorem prepend (p : Station) (gs : List (Job p)) (z : Site) (w : Path) (t : ℕ)
    (early : ∀ k<t, ¬p.inside (S z k w)) (rest : WalkRestart.future t w ∈ run p gs (S z t w)) : w∈run p gs z := by
  cases gs with
  | nil => trivial
  | cons g gs =>
    obtain ⟨i,rec,more⟩ := Set.mem_iUnion.mp rest
    obtain ⟨hit,near,endAt,pre⟩ := (FirstStation.label_iff _ _ _ _).mp rec
    refine Set.mem_iUnion.mpr ⟨(t+i.1,i.2),(FirstStation.label_iff _ _ _ _).mpr ⟨hit,near,?_,?_⟩,?_⟩
    · change S z (t+i.1) w=i.2; rw [restart]; exact endAt
    · intro a ha; by_cases before : a<t
      · exact early a before
      · obtain ⟨b,eq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt before)
        subst a; rw [restart]; exact pre _ (by change t+b < t+i.1 at ha; omega)
    · change WalkRestart.future (t+i.1) w ∈ ReturnKernel.bind (g.body i.2) (run p gs)
      rw [←future_add]; exact more

end
end ForestStation

namespace ExteriorStep
open Set MeasureTheory PlanarExcursion FirstStation StationJobs JobStreams
open RadialMarks FactorialLadder LadderRoutes ReflectedLevels ReflectedWords
open PointHitting (length)
open scoped ENNReal
noncomputable section

def gate (s : ℝ) (x : Site) (inward : Bool) : Station where
  inside z := if inward then s-1 ≤ length (z-x) ∧ length (z-x) ≤ s else s ≤ length (z-x) ∧ length (z-x) ≤ s+1
  ready z := shell s (z-x)

lemma gate_lower (s : ℝ) (x z : Site) (arr : Bool) (h : (gate s x arr).inside z) : s-1≤length (z-x) := by
  cases arr with
  | false => have p : s ≤ length (z-x) := h.1; linarith
  | true => exact h.1

lemma single {B : ℝ} (hB : 4≤B) (cap j : ℕ) (b : Bool) (z : Site) :
    μ (ReflectedWords.event hB cap j [b] z)=MarkedRestart.mass (kernel hB cap) stepLaw b (j,z) := by
  have eq : ReflectedWords.event hB cap j [b] z = ⋃ i : ℕ × Site, WalkRestart.past i.1 ⁻¹' record hB cap j b z i := by
    ext w; constructor
    · intro hw; obtain ⟨i,rec,_⟩ := Set.mem_iUnion.mp hw; exact Set.mem_iUnion.mpr ⟨i,rec⟩
    · intro hw; obtain ⟨i,rec⟩ := Set.mem_iUnion.mp hw; exact Set.mem_iUnion.mpr ⟨i,rec,trivial⟩
  rw [eq,measure_iUnion]
  · rfl
  · exact fun i l ne => (kernel hB cap).disj (j,z) (show (b,i)≠(b,l) from fun e => ne (Prod.mk.inj e).2)
  · exact fun _ => (Set.to_countable _).measurableSet.preimage (by unfold WalkRestart.past; fun_prop)

def task {B : ℝ} (hB : 4≤B) (cap j : ℕ) (arr b : Bool) (x : Site) : Task where
  region := gate (start B j) x arr
  job := {
    body := StoppedWord.label hB cap j [b] x
    weight := ENNReal.ofReal ((1+err B)*idealW hB cap j b)
    disjoint := StoppedWord.disjoint _ _ _ _ _
    mass := by intro z hz; rw [StoppedWord.mass,single]; exact (mass_bounds hB cap j b (z-x) hz).2
    finish := by
      intro z i w hw
      have e := StoppedWord.endpoint _ _ _ _ _ _ _ ((StoppedWord.label_iff _ _ _ _ _ _ _ _).mp hw)
      change S (z-x) i.1 w=i.2-x at e
      rw [ForestStation.shift] at e; exact sub_left_inj.mp e }

lemma floor {B : ℝ} (hB : 4≤B) (cap j : ℕ) (b : Bool) (z : Site) (w : Path) (i : ℕ × Site)
    (rec : w∈WalkRestart.past i.1 ⁻¹' record hB cap j b z i) :
    ∀ t ≤ i.1, radius B (j+1)-1 ≤ length (S z t w) := by
  by_cases atC : j=cap
  · cases b with
    | false => simp [record,atC] at rec
    | true =>
      have rr : w∈WalkRestart.past i.1 ⁻¹' InwardReturn.label (radius B (j+1)) z i := by simpa [record,atC] using rec
      obtain ⟨⟨_,pre⟩,atI,sh⟩ := InwardReturn.label_iff.mp rr
      intro t ht; rcases ht.lt_or_eq with lt|rfl
      · linarith [pre _ lt]
      · rw [atI]; exact sh.1
  · have rr : w∈WalkRestart.past i.1 ⁻¹' LevelTrace.label (hop B hB (j+1) (by omega) b) z i := by simpa [record,atC] using rec
    obtain ⟨⟨_,pre⟩,atI,sh⟩ := LevelTrace.label_iff.mp rr
    intro t ht; rcases ht.lt_or_eq with lt|rfl
    · have v := (pre _ lt).1; change radius B (j+1) < length (S z t w) at v; linarith
    · rw [atI]; apply le_trans _ sh.1
      apply sub_le_sub_right
      cases b with
      | true => exact le_rfl
      | false => exact BoundedBody.radius_mono (by linarith) (by omega : j+1≤j+1+2)

end
end ExteriorStep

namespace StepReach
open Set MeasureTheory PlanarExcursion FirstStation StationJobs JobStreams ExteriorStep
open PointHitting (length)
open RadialMarks FactorialLadder LadderRoutes ReflectedLevels
noncomputable section

lemma gate_upper (s : ℝ) (x z : Site) (arr : Bool) (h : (gate s x arr).inside z) : length (z-x) ≤ s+1 := by
  cases arr with
  | false => exact h.2
  | true => have p : length (z-x) ≤ s := h.2; linarith

lemma record_end {B : ℝ} (hB : 4≤B) (cap j : ℕ) (b : Bool) (edge : b=true → 0<j)
    (z : Site) (w : Path) (i : ℕ × Site) (rec : w∈WalkRestart.past i.1 ⁻¹' record hB cap j b z i) :
    S z i.1 w=i.2 ∧ shell (start B (move j b)) i.2 ∧ (if b then length i.2 ≤ start B (move j b) else start B (move j b) ≤ length i.2) := by
  have sh := next_valid hB cap j b edge z i (Set.nonempty_iff_ne_empty.mp ⟨_,rec⟩)
  by_cases eq : j=cap
  · cases b with
    | false => simp [record,eq] at rec
    | true =>
      have rr : w∈WalkRestart.past i.1 ⁻¹' InwardReturn.label (radius B (j+1)) z i := by simpa [record,eq] using rec
      obtain ⟨⟨hit,_⟩,endAt,_⟩ := InwardReturn.label_iff.mp rr
      have rad : start B (move j true)=radius B (j+1) := by cases j <;> first | rfl | exact False.elim (Nat.lt_irrefl 0 (edge rfl))
      refine ⟨endAt,sh,?_⟩; simp only [if_true,rad]; rwa [endAt] at hit
  · have rr : w∈WalkRestart.past i.1 ⁻¹' LevelTrace.label (hop B hB (j+1) (by omega) b) z i := by simpa [record,eq] using rec
    obtain ⟨⟨hit,_⟩,endAt,_⟩ := LevelTrace.label_iff.mp rr
    rw [endAt] at hit
    refine ⟨endAt,sh,?_⟩
    cases b with
    | false => exact hit
    | true => cases j with
              | zero => exact (Nat.lt_irrefl 0 (edge rfl)).elim
              | succ j => exact hit

lemma before_lo {B : ℝ} (hB : 4≤B) (cap j : ℕ) (b : Bool) (z : Site) (w : Path) (i : ℕ × Site)
    (rec : w∈WalkRestart.past i.1 ⁻¹' record hB cap j b z i) (t : ℕ) (ht : t < i.1) : radius B (j+1) < length (S z t w) := by
  by_cases eq : j=cap
  · cases b with
    | false => simp [record,eq] at rec
    | true =>
      have rr : w∈WalkRestart.past i.1 ⁻¹' InwardReturn.label (radius B (j+1)) z i := by simpa [record,eq] using rec
      exact (InwardReturn.label_iff.mp rr).1.2 _ ht
  · have rr : w∈WalkRestart.past i.1 ⁻¹' LevelTrace.label (hop B hB (j+1) (by omega) b) z i := by simpa [record,eq] using rec
    exact ((LevelTrace.label_iff.mp rr).1.2 _ ht).1

lemma before_hi {B : ℝ} (hB : 4≤B) {cap j : ℕ} (ne : j≠cap) (b : Bool) (z : Site) (w : Path) (i : ℕ × Site)
    (rec : w∈WalkRestart.past i.1 ⁻¹' record hB cap j b z i) (t : ℕ) (ht : t < i.1) : length (S z t w) < radius B (j+3) := by
  have rr : w∈WalkRestart.past i.1 ⁻¹' LevelTrace.label (hop B hB (j+1) (by omega) b) z i := by simpa [record,ne] using rec
  exact ((LevelTrace.label_iff.mp rr).1.2 _ ht).2

lemma prepend (gs : List Task) (z : Site) (w : Path) (t : ℕ)
    (early : ∀ g ts, gs=g::ts → ∀ k<t, ¬g.region.inside (S z k w))
    (rest : WalkRestart.future t w ∈ paths gs (S z t w)) : w∈paths gs z := by
  cases gs with
  | nil => trivial
  | cons g gs =>
    obtain ⟨i,rec,more⟩ := Set.mem_iUnion.mp rest
    obtain ⟨hit,near,endAt,pre⟩ := (FirstStation.label_iff _ _ _ _).mp rec
    refine Set.mem_iUnion.mpr ⟨(t+i.1,i.2),(FirstStation.label_iff _ _ _ _).mpr ⟨hit,near,?_,?_⟩,?_⟩
    · change S z (t+i.1) w=i.2; rw [restart]; exact endAt
    · intro a ha; by_cases before : a<t
      · exact early g gs rfl a before
      · obtain ⟨b,eq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt before)
        subst a; rw [restart]; exact pre _ (by change t+b < t+i.1 at ha; omega)
    · change WalkRestart.future (t+i.1) w ∈ ReturnKernel.bind (g.job.body i.2) (paths gs)
      rw [←future_add]; exact more

lemma retain {B : ℝ} (hB : 4≤B) (cap j : ℕ) (arr b : Bool) (x z : Site) (w : Path) (i : ℕ × Site)
    (startOk : (gate (start B j) x arr).inside z) (sh : shell (start B j) (z-x))
    (rec : w∈WalkRestart.past i.1 ⁻¹' record hB cap j b (z-x) i) (gs : List Task)
    (rest : WalkRestart.future i.1 w∈paths gs (i.2+x)) : w∈paths (task hB cap j arr b x::gs) z := by
  have zero : WalkRestart.future 0 w=w := by funext k; simp [WalkRestart.future]
  refine Set.mem_iUnion.mpr ⟨(0,z),(FirstStation.label_iff _ _ _ _).mpr ⟨startOk,sh,by simp [S,Erdos1165.position_zero],by simp⟩,?_⟩
  change WalkRestart.future 0 w ∈ ReturnKernel.bind ((task hB cap j arr b x).job.body z) (paths gs)
  rw [zero]
  refine Set.mem_iUnion.mpr ⟨(i.1,i.2+x),?_,rest⟩
  apply (StoppedWord.label_iff hB cap j [b] x z (i.1,i.2+x) w).mpr
  refine ⟨i,rec,0,?_,by simp⟩
  change (0,i.2+x-x)=(0,i.2)
  simp

end
end StepReach

namespace FilteredSteps
open Set MeasureTheory PlanarExcursion FirstStation StationJobs JobStreams ExteriorStep StepReach
open RadialMarks FactorialLadder LadderRoutes ReflectedLevels ReflectedWords
open PointHitting (length)
noncomputable section

def takeLevel (high : Bool) (cut j : ℕ) : Bool := if high then decide (cut<j) else decide (j≤cut)

def program {B : ℝ} (hB : 4≤B) (cap cut : ℕ) (high : Bool) (x : Site) : ℕ → Bool → List Bool → List Task
  | _,_,[] => []
  | j,arr,b::bs =>
    let rest := program hB cap cut high x (move j b) b bs
    if takeLevel high cut j then task hB cap j arr b x::rest else rest

def boundary (B : ℝ) (cut : ℕ) (high : Bool) (x : Site) :=
  if high then gate (start B (cut+1)) x false else gate (start B cut) x true

lemma head (B : ℝ) (hB : 4≤B) (cap cut : ℕ) (high : Bool) (x : Site) (j : ℕ) (arr : Bool)
    (drop : takeLevel high cut j=false) (bs : List Bool) (g : Task) (gs : List Task)
    (h : program hB cap cut high x j arr bs=g::gs) : g.region=boundary B cut high x := by
  induction bs generalizing j arr with
  | nil => simp [program] at h
  | cons b bs ih =>
    have tail : program hB cap cut high x (move j b) b bs=g::gs := by simpa [program,drop] using h
    by_cases kept : takeLevel high cut (move j b)=true
    · cases bs with
      | nil => simp [program] at tail
      | cons e es =>
        simp only [program,kept,if_true,List.cons.injEq] at tail
        rw [←tail.1]
        cases high <;> cases b <;> simp [takeLevel,move] at drop kept <;>
          simp only [task,boundary,Bool.false_eq_true,if_false,if_true,move] <;> congr 2 <;> omega
    · exact ih (move j b) b (Bool.eq_false_iff.mpr kept) tail

lemma from_step (B : ℝ) (hB : 4≤B) (cap cut : ℕ) (c : cut<cap) (high : Bool) (x : Site) (j : ℕ)
    (drop : takeLevel high cut j=false) (b : Bool) (bs : List Bool) (g : Task) (gs : List Task)
    (h : program hB cap cut high x (move j b) b bs=g::gs) : g.region=boundary B cut high x := by
  apply head B hB cap cut high x j true drop (b::bs) g gs
  simpa [program,drop] using h

theorem observed {B : ℝ} (hB : 4≤B) (cap cut : ℕ) (c : cut<cap) (high : Bool) (x : Site)
    (j : ℕ) (arr : Bool) (bs : List Bool) (z : Site) (w : Path) (hz : shell (start B j) (z-x))
    (gateOk : (gate (start B j) x arr).inside z) (allowed : safe j bs)
    (hw : w∈ReflectedWords.event hB cap j bs (z-x)) :
    w∈paths (program hB cap cut high x j arr bs) z := by
  induction bs generalizing j arr z w with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨i,rec,tail⟩ := Set.mem_iUnion.mp hw
    have ⟨atI,shellI,direct⟩ := record_end hB cap j b allowed.1 (z-x) w i rec
    have ends : S z i.1 w=i.2+x := by rw [ForestStation.shift] at atI; exact sub_eq_iff_eq_add.mp atI
    have good : (gate (start B (move j b)) x b).inside (i.2+x) := by
      cases b with
      | false => simpa [gate] using And.intro direct shellI.2
      | true => simpa [gate] using And.intro shellI.1 direct
    change WalkRestart.future i.1 w∈ReflectedWords.event hB cap (move j b) bs i.2 at tail
    let t := program hB cap cut high x (move j b) b bs
    have rest : WalkRestart.future i.1 w∈paths t (i.2+x) := ih _ _ _ _ (by simpa using shellI) good allowed.2 (by simpa using tail)
    cases keep : takeLevel high cut j with
    | true =>
      simpa only [program,keep,if_true] using retain hB cap j arr b x z w i gateOk hz rec t rest
    | false =>
      simp only [program,keep,Bool.false_eq_true,if_false]
      apply StepReach.prepend t z w i.1 _ (ends ▸ rest)
      intro g gs eq k hk
      rw [from_step B hB cap cut c high x j keep b bs g gs eq]
      cases high with
      | false =>
        have cmp : start B cut ≤ radius B (j+1) := BoundedBody.radius_mono (by linarith) (by simp [takeLevel] at keep; omega : cut+2≤j+1)
        have low := before_lo hB cap j b (z-x) w i rec k hk
        intro enter
        have up : length (S z k w-x) ≤ start B cut := enter.2
        rw [←ForestStation.shift] at up
        linarith
      | true =>
        have jc : j≤cut := by simpa [takeLevel] using keep
        have cmp : radius B (j+3) ≤ start B (cut+1) := BoundedBody.radius_mono (by linarith) (by omega : j+3≤cut+1+2)
        have up := before_hi hB (by omega : j≠cap) b (z-x) w i rec k hk
        intro enter
        have low : start B (cut+1) ≤ length (S z k w-x) := enter.1
        rw [←ForestStation.shift] at low; linarith

end
end FilteredSteps

namespace WindowSplice
open Filter Set Real WindowLaw WindowSum WindowProfiles SuccessfulChain BranchEntropy BranchScaling
open scoped Topology
noncomputable section

theorem comparable {ζ η : ℝ} (hp : 0<ζ) (he : 0<η) (j : ℕ) :
    ∀ᶠ n in atTop, ∀ a a', near ζ (n+1) a → near ζ (n+1) a' →
      success ζ j n a ≤ exp (η*L n)*success ζ j n a' := by
  classical
  have pp := (tendsto_add_atTop_nat 1).eventually (parent_pos hp)
  filter_upwards [WindowLaw.uniform hp (show 0<η/2 by linarith) j,pp,eventually_ge_atTop 2] with n h pp hn a a' ha ha'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  let n := l+1
  have lp : 0<L n := log_pos (by exact_mod_cast (show 1<n by dsimp [n]; omega))
  have each (b) (hb : b∈band ζ n) : mass a b (BranchLaw.outward j n) ≤ exp (η*L n)*mass a' b (BranchLaw.outward j n) := by
    have h1 := (abs_lt.mp (h _ b ha (Finset.mem_filter.mp hb).2)).2
    have h2 := (abs_lt.mp (h _ b ha' (Finset.mem_filter.mp hb).2)).1
    change log (mass a b (BranchLaw.outward j n))/L n- (-(1+ζ)) < η/2 at h1
    change -(η/2) < log (mass a' b (BranchLaw.outward j n))/L n- (-(1+ζ)) at h2
    have d : log (mass a b (BranchLaw.outward j n))/L n-log (mass a' b (BranchLaw.outward j n))/L n ≤ η := by linarith
    rw [←sub_div] at d
    have e := (div_le_iff₀ lp).mp d
    have pos := WindowSum.positive (j:=j) (n:=n) (b:=b) (pp _ ha)
    have pos' := WindowSum.positive (j:=j) (n:=n) (b:=b) (pp _ ha')
    apply (log_le_log_iff pos (mul_pos (exp_pos _) pos')).mp
    rw [log_mul (exp_pos _).ne' pos'.ne',log_exp]; linarith
  change (∑ b ∈ band ζ n, mass a b (BranchLaw.outward j n)*success ζ j l b) ≤
    exp (η*L n)*(∑ b ∈ band ζ n, mass a' b (BranchLaw.outward j n)*success ζ j l b)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro b hb
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (each b hb) (SuccessfulChain.nonneg _ _ _ _)

private lemma mass_nonneg (j n a b : ℕ) : 0 ≤ mass a b (BranchLaw.outward j n) := by
  have r := WindowSum.bias_range j n
  unfold mass; positivity [r.1,sub_nonneg.mpr r.2.le]

def upper (ζ : ℝ) (j t : ℕ) : ℕ → ℕ → ℝ
  | 0,_ => 1
  | d+1,a => ∑ b ∈ band ζ (t+d+1), mass a b (BranchLaw.outward j (t+d+1))*upper ζ j t d b

lemma factor {ζ : ℝ} (hp : 0<ζ) (j t d : ℕ) (v : ℝ)
    (hv : ∀ a, near ζ (t+1) a → v ≤ success ζ j t a) (a : ℕ) (ha : near ζ (t+d+1) a) :
    upper ζ j t d a*v ≤ success ζ j (t+d) a := by
  classical
  induction d generalizing a with
  | zero => simpa [upper] using hv a ha
  | succ d ih =>
    change (∑ b ∈ band ζ (t+d+1), _)*v ≤ ∑ b ∈ band ζ (t+d+1), _
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum; intro b hb
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih b (Finset.mem_filter.mp hb).2) (mass_nonneg ..)

end
end WindowSplice

namespace ForestCut
open RadialForests WindowLaw WindowProfiles
noncomputable section

def trim : (hi lo : List ℕ) → Tree (hi++lo) → Tree hi
  | [],_,_ => ()
  | _::hi,lo,t => t.map (trim hi lo)

def leaves : (hi lo : List ℕ) → Tree (hi++lo) → List (Tree lo)
  | [],_,t => [t]
  | _::hi,lo,t => t.flatMap (leaves hi lo)

def bottom : List ℕ → ℕ → ℕ
  | [],m => m
  | a::hi,_ => bottom hi a

private lemma map_split {α β : Type} (f : α → β) (ns : List ℕ) (g : List α) :
    (ns.splitLengths g).map (List.map f)=ns.splitLengths (g.map f) := by
  induction ns generalizing g with
  | nil => rfl
  | cons n ns ih => simp [List.splitLengths,ih,List.map_take,List.map_drop]

private lemma peel {k m : ℕ} {cs : List ℕ} {f : List (Tree (k::cs))} (hf : f∈forests (k::cs) m) :
    ∃ a∈allocations m k, ∃ g∈forests cs k, assemble (a,g)=f := by
  classical
  obtain ⟨⟨a,g⟩,pair,rfl⟩ := Finset.mem_image.mp hf
  exact ⟨a,(Finset.mem_product.mp pair).1,g,(Finset.mem_product.mp pair).2,rfl⟩

theorem project (hi lo : List ℕ) (m : ℕ) (f : List (Tree (hi++lo))) (hf : f∈forests (hi++lo) m) :
    f.map (trim hi lo)∈forests hi m ∧ f.flatMap (leaves hi lo)∈forests lo (bottom hi m) := by
  classical
  induction hi generalizing m with
  | nil =>
    have len := roots hf
    constructor
    · change f.map (fun _ => ()) ∈ ({List.replicate m ()}:Finset _)
      simp [List.map_const,len]
    · simpa [leaves,bottom] using hf
  | cons k hi ih =>
    change f ∈ forests (k::(hi++lo)) m at hf
    obtain ⟨a,ha,g,hg,eq⟩ := peel (cs:=hi++lo) hf
    subst f
    obtain ⟨trimmed,base⟩ := ih k g hg
    have flat : (assemble (a,g)).flatten=g := List.flatten_splitLengths _ _ (by rw [sizes_sum ha,roots hg])
    constructor
    · apply Finset.mem_image.mpr
      refine ⟨(a,g.map (trim hi lo)),Finset.mem_product.mpr ⟨ha,trimmed⟩,?_⟩
      exact (map_split (trim hi lo) (sizes a) g).symm
    · change (assemble (a,g)).flatMap (fun t => t.flatMap (leaves hi lo))∈forests lo (bottom hi k)
      have e (xs : List (List (Tree (hi++lo)))) : xs.flatMap (fun t => t.flatMap (leaves hi lo))=xs.flatten.flatMap (leaves hi lo) := by
        induction xs with
        | nil => rfl
        | cons x xs ih => simp [ih]
      rw [e,flat]; exact base

def slices (ζ : ℝ) (r : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | d+1 => ((band ζ (r+d+1)) ×ˢ slices ζ r d).image (fun p => p.1 :: p.2)

theorem cut {ζ : ℝ} (r d : ℕ) {cs : List ℕ} (h : cs∈families ζ (r+d)) :
    ∃ hi ∈ slices ζ r d, ∃ lo ∈ families ζ r, cs=hi++lo := by
  induction d generalizing cs with
  | zero => exact ⟨[],Finset.mem_singleton_self _,cs,h,rfl⟩
  | succ d ih =>
    obtain ⟨⟨k,tail⟩,mem,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hk,ht⟩ := Finset.mem_product.mp mem
    obtain ⟨hi,hhi,lo,hlo,rfl⟩ := ih ht
    exact ⟨k::hi,Finset.mem_image.mpr ⟨(k,hi),Finset.mem_product.mpr ⟨hk,hhi⟩,rfl⟩,lo,hlo,rfl⟩

theorem bottom_near {ζ : ℝ} {r d : ℕ} {hi : List ℕ} (hh : hi∈slices ζ r d)
    {m : ℕ} (hm : near ζ (r+d+1) m) : near ζ (r+1) (bottom hi m) := by
  classical
  induction d generalizing hi m with
  | zero =>
    obtain rfl := Finset.mem_singleton.mp hh; exact hm
  | succ d ih =>
    obtain ⟨⟨k,tail⟩,mem,rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨hk,ht⟩ := Finset.mem_product.mp mem
    exact ih ht (Finset.mem_filter.mp hk).2

end
end ForestCut

namespace WideOriginStreams
open Set MeasureTheory PlanarExcursion FirstStation StationJobs JobStreams ExteriorStep StepReach
open RadialMarks FactorialLadder LadderRoutes ReflectedLevels ReflectedWords
open PointHitting (length)
open WindowLaw WindowProfiles SuccessfulWalk RadiusCalibration RadialForests ForestConcatenation ManyExcursions FilteredSteps
noncomputable section

lemma approach {B : ℝ} (hB : 4≤B) (cap cut : ℕ) (hc : cut<cap) (high : Bool) (x : Site) (bs : List Bool)
    (w : Path) (i : ℕ × Site)
    (entry : w∈WalkRestart.past i.1 ⁻¹' InwardReturn.label (start B cap) (-x) i)
    (safe : ReflectedWords.safe cap bs)
    (tail : WalkRestart.future i.1 w∈ReflectedWords.event hB cap cap bs i.2) :
    w∈paths (program hB cap cut high x cap true bs) 0 := by
  obtain ⟨⟨enter,prior⟩,atI,sh⟩ := InwardReturn.label_iff.mp entry
  have shift (k) : S (-x) k w=S 0 k w-x := by simpa only [zero_sub] using ForestStation.shift 0 x k w
  rw [shift] at atI
  have hit : length i.2 ≤ start B cap := by simpa only [shift,atI] using enter
  have begin : (gate (start B cap) x true).inside (S 0 i.1 w) := by
    change start B cap-1≤length (S 0 i.1 w-x) ∧ length (S 0 i.1 w-x) ≤ start B cap
    rw [atI]; exact ⟨sh.1,hit⟩
  apply StepReach.prepend _ _ _ i.1 _ (observed hB cap cut hc high x cap true bs _ _ (by rwa [atI]) begin safe (by rwa [atI]))
  intro g gs eq t ht
  have p := prior t ht
  rw [shift] at p
  cases high with
  | false =>
    have gateEq := FilteredSteps.head B hB cap cut false x cap true (by simp [takeLevel,hc.not_ge]) bs g gs eq
    rw [gateEq]; intro inside
    have h : length (S 0 t w-x) ≤ start B cut := inside.2
    have q : start B cut ≤ start B cap := BoundedBody.radius_mono (by linarith) (by omega : cut+2≤cap+2)
    linarith
  | true =>
    cases bs with
    | nil => simp [program] at eq
    | cons b bs =>
      simp only [program,takeLevel,if_true,decide_eq_true hc,if_true,List.cons.injEq] at eq
      rw [←eq.1]; intro inside
      have h : length (S 0 t w-x) ≤ start B cap := inside.2
      linarith

theorem forest (ζ ε : ℝ) (j n m K : ℕ) (x : Site) (w : Path) (hw : w∈WideCompactOrigin.event ζ ε j n m K x) :
    ∃ cs ∈ families ζ n, ∃ f ∈ forests cs m, ∀ cut < ManyExcursions.cap j cs, ∀ high,
      w∈paths (program (admissible n) (ManyExcursions.cap j cs) cut high x (ManyExcursions.cap j cs) true (bits cs f)) 0 := by
  obtain ⟨i,entry,rest⟩ := Set.mem_iUnion.mp hw
  obtain ⟨cs,h⟩ := Set.mem_iUnion.mp rest.1
  obtain ⟨fc,h⟩ := Set.mem_iUnion.mp h
  obtain ⟨bs,h⟩ := Set.mem_iUnion.mp h
  obtain ⟨word,walk⟩ := Set.mem_iUnion.mp h
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp word
  refine ⟨cs,fc,f,hf,fun cut hc high => ?_⟩
  have eq : start (base n) (ManyExcursions.cap j cs)=outer j n := by simp only [ManyExcursions.cap,(shape fc).1,outer]
  exact approach (admissible n) _ cut hc high x _ w i (by rwa [eq]) (forest_eval (admissible n) j cs m f hf).allowed walk

end
end WideOriginStreams

namespace ContourProgram
open RadialForests ForestWords ForestConcatenation LadderRoutes ReflectedWords
open JobStreams FilteredSteps ManyExcursions
noncomputable section

def lastDir : Bool → List Bool → Bool
  | a,[] => a
  | _,b::bs => lastDir b bs

lemma last_append (arr : Bool) (a b : List Bool) : lastDir arr (a++b)=lastDir (lastDir arr a) b := by
  induction a generalizing arr with
  | nil => rfl
  | cons b bs ih => exact ih b

lemma last_body (arr : Bool) (cs : List ℕ) (t : Tree cs) : lastDir arr (body cs t)=false := by
  cases cs with
  | nil => rfl
  | cons b cs => change lastDir arr (_++[false])=_; rw [last_append]; rfl

variable {B : ℝ} (hB : 4≤B) (cap cut : ℕ) (high : Bool) (x : PlanarExcursion.Site)

def mark (s : ℕ) (arr b : Bool) := if takeLevel high cut s then [ExteriorStep.task hB cap s arr b x] else []

lemma cons (s : ℕ) (arr b : Bool) (bs : List Bool) :
    program hB cap cut high x s arr (b::bs) =
      mark hB cap cut high x s arr b ++ program hB cap cut high x (move s b) b bs := by
  simp only [program,mark]; split <;> rfl

lemma append (s : ℕ) (arr : Bool) (a b : List Bool) :
    program hB cap cut high x s arr (a++b) =
    program hB cap cut high x s arr a ++ program hB cap cut high x (finish s a) (lastDir arr a) b := by
  induction a generalizing s arr with
  | nil => rfl
  | cons bit bs ih =>
    simp only [List.cons_append,cons,finish,lastDir,ih,List.append_assoc]

/-- The root-level inward mark between consecutive child bodies uses the
arrival orientation of the previous step. -/
def loop {α : Type} (markIn : Bool → List JobStreams.Task) (child : α → List JobStreams.Task) :
    Bool → List α → List JobStreams.Task
  | _,[] => []
  | arr,t::ts => markIn arr++child t++loop markIn child false ts

def afterChildren {α : Type} (arr : Bool) (ts : List α) := if ts.isEmpty then arr else false

lemma loops (j : ℕ) (cs : List ℕ) (ts : List (Tree cs)) (arr : Bool) :
    let s := j+cs.length+1
    program hB cap cut high x s arr (ts.flatMap (code cs)) =
      loop (fun a => mark hB cap cut high x s a true)
        (fun t => program hB cap cut high x (j+cs.length) true (body cs t)) arr ts := by
  dsimp only
  induction ts generalizing arr with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.flatMap_cons,loop,append,code,cons,lastDir,last_body]
    rw [show move (j+cs.length+1) true=j+cs.length by simp [move]]
    change _++program hB cap cut high x (finish (j+cs.length) (body cs t)) false _=_
    rw [(BoundedBody.tree j cs t).2,ManyExcursions.cap,ih]

lemma loop_end (j : ℕ) (cs : List ℕ) (ts : List (Tree cs)) (arr : Bool) :
    let s := j+cs.length+1
    finish s (ts.flatMap (code cs))=s ∧ lastDir arr (ts.flatMap (code cs))=afterChildren arr ts := by
  dsimp only
  induction ts generalizing arr with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    rw [List.flatMap_cons,BoundedBody.finish_append,last_append]
    change finish (finish (move (j+cs.length+1) true) (body cs t)) _=_ ∧ lastDir (lastDir true (body cs t)) _=_
    rw [show move (j+cs.length+1) true=j+cs.length by simp [move],(BoundedBody.tree j cs t).2,last_body]
    exact ⟨(ih false).1,(ih false).2.trans (by simp [afterChildren])⟩

lemma children (j : ℕ) (k : ℕ) (cs : List ℕ) (ts : Tree (k::cs)) (arr : Bool) :
    let s := j+cs.length+1
    program hB cap cut high x s arr (body (k::cs) ts) =
      loop (fun a => mark hB cap cut high x s a true)
        (fun t => program hB cap cut high x (j+cs.length) true (body cs t)) arr ts ++
      mark hB cap cut high x s (afterChildren arr ts) false := by
  change program hB cap cut high x _ arr (ts.flatMap (code cs)++[false])=_
  rw [append,(loop_end j cs ts arr).1,(loop_end j cs ts arr).2,loops]
  simp only [program,mark]

end
end ContourProgram

namespace ContourCut
open RadialForests ForestWords ForestConcatenation LadderRoutes ReflectedWords
open JobStreams FilteredSteps ManyExcursions ContourProgram ForestCut
noncomputable section

private lemma drop_high {B : ℝ} (hB : 4≤B) (cap cut : ℕ) (x : PlanarExcursion.Site)
    (j : ℕ) (arr : Bool) (bs : List Bool) (bd : BoundedBody.below (cut+1) j bs) :
    program hB cap cut true x j arr bs=[] := by
  induction bs generalizing j arr with
  | nil => rfl
  | cons b bs ih =>
    have jle : j≤cut := by have := bd.1; omega
    simp only [program,takeLevel,if_true,decide_eq_true_eq,if_neg (by omega : ¬cut<j)]
    exact ih _ _ bd.2

lemma loop_map {α β : Type} (markIn : Bool → List Task) (A : α → List Task) (B : β → List Task) (f : α → β)
    (h : ∀ a, A a=B (f a)) (arr : Bool) (xs : List α) : loop markIn A arr xs=loop markIn B arr (xs.map f) := by
  induction xs generalizing arr with
  | nil => rfl
  | cons x xs ih => simp only [loop,List.map_cons,h,ih]

theorem high_tree {B : ℝ} (hB : 4≤B) (cap j : ℕ) (x : PlanarExcursion.Site) (hi lo : List ℕ) (arr : Bool) (t : Tree (hi++lo)) :
    let cut := j+lo.length
    let s := cut+hi.length
    program hB cap cut true x s arr (body (hi++lo) t)=
      program hB cap cut true x s arr (body hi (trim hi lo t)) := by
  dsimp only
  induction hi generalizing arr with
  | nil =>
    have d := drop_high hB cap (j+lo.length) x _ arr _ (BoundedBody.tree j lo t).1
    change program hB cap (j+lo.length) true x _ arr (body lo t)=_
    simp only [List.length_nil,Nat.add_zero] at *
    rw [d]; simp [trim,body,program,takeLevel]
  | cons k hi ih =>
    let cut := j+lo.length
    let s := cut+hi.length+1
    have level : j+(hi++lo).length+1=s := by dsimp [s,cut]; simp; omega
    have lev : j+(hi++lo).length=cut+hi.length := by dsimp [cut]; simp; omega
    change program hB cap cut true x s arr (body (k::(hi++lo)) t)=program hB cap cut true x s arr (body (k::hi) (t.map (trim hi lo)))
    have a := children hB cap cut true x j k (hi++lo) t arr
    rw [level,lev] at a
    rw [a,children hB cap cut true x cut k hi (t.map (trim hi lo)) arr]
    congr 1
    · exact loop_map _ _ (fun (t : Tree hi) => program hB cap cut true x (cut+hi.length) true (body hi t)) (trim hi lo) (fun v => ih true v) arr t
    · simp [afterChildren,s]

lemma empty_loop {α : Type} (A : α → List Task) (arr : Bool) (xs : List α) :
    loop (fun _ => []) A arr xs=xs.flatMap A := by
  induction xs generalizing arr with
  | nil => rfl
  | cons x xs ih => simp [loop,ih]

theorem low_tree {B : ℝ} (hB : 4≤B) (cap j : ℕ) (x : PlanarExcursion.Site) (hi lo : List ℕ) (t : Tree (hi++lo)) :
    let cut := j+lo.length
    let s := cut+hi.length
    program hB cap cut false x s true (body (hi++lo) t)=
      (leaves hi lo t).flatMap (fun v => program hB cap cut false x cut true (body lo v)) := by
  dsimp only
  induction hi with
  | nil => simp [leaves]
  | cons k hi ih =>
    let cut := j+lo.length
    let s := cut+hi.length+1
    have level : j+(hi++lo).length+1=s := by dsimp [s,cut]; simp; omega
    have lev : j+(hi++lo).length=cut+hi.length := by dsimp [cut]; simp; omega
    change program hB cap cut false x s true (body (k::(hi++lo)) t)=_
    have a := children hB cap cut false x j k (hi++lo) t true
    rw [level,lev] at a
    rw [a]
    have gone (ar b : Bool) : mark hB cap cut false x s ar b=[] := by simp [mark,takeLevel,s]
    simp only [gone,empty_loop,List.append_nil,leaves,List.flatMap_assoc]
    exact congrArg (fun F => t.flatMap F) (funext fun u => ih u)

end
end ContourCut

namespace ForestJobsCut
open RadialForests ForestWords ForestConcatenation LadderRoutes ReflectedWords
open JobStreams FilteredSteps ManyExcursions ContourProgram ContourCut ForestCut
noncomputable section

def upper {B : ℝ} (hB : 4≤B) (j : ℕ) (hi : List ℕ) (f : List (Tree hi)) (x : PlanarExcursion.Site) :=
  let top := j+hi.length+1
  program hB top j true x top true (bits hi f)

def inner {B : ℝ} (hB : 4≤B) (cap j : ℕ) (lo : List ℕ) (f : List (Tree lo)) (x : PlanarExcursion.Site) :=
  let cut := j+lo.length
  f.flatMap (fun t => program hB cap cut false x cut true (body lo t))

lemma upper_eq {B : ℝ} (hB : 4≤B) (j : ℕ) (hi lo : List ℕ) (f : List (Tree (hi++lo))) (x : PlanarExcursion.Site) :
    let cut := j+lo.length
    let top := cut+hi.length+1
    program hB top cut true x top true (bits (hi++lo) f)=upper hB cut hi (f.map (trim hi lo)) x := by
  dsimp only
  let cut := j+lo.length
  let top := cut+hi.length+1
  have lv : j+(hi++lo).length=cut+hi.length := by dsimp [cut]; simp; omega
  have lv' : j+(hi++lo).length+1=top := by rw [lv]
  have a := loops hB top cut true x j (hi++lo) f true
  rw [lv',lv] at a
  change program hB top cut true x top true (f.flatMap (code (hi++lo))) = _
  rw [a]
  unfold upper bits
  rw [loops]
  exact ContourCut.loop_map _ _ (fun (t : Tree hi) => program hB top cut true x (cut+hi.length) true (body hi t)) (trim hi lo) (fun t => high_tree hB top j x hi lo true t) true f

lemma inner_eq {B : ℝ} (hB : 4≤B) (j : ℕ) (hi lo : List ℕ) (f : List (Tree (hi++lo))) (x : PlanarExcursion.Site) :
    let cut := j+lo.length
    let top := cut+hi.length+1
    program hB top cut false x top true (bits (hi++lo) f)=inner hB top j lo (f.flatMap (leaves hi lo)) x := by
  dsimp only
  let cut := j+lo.length
  let top := cut+hi.length+1
  have lv : j+(hi++lo).length=cut+hi.length := by dsimp [cut]; simp; omega
  have lv' : j+(hi++lo).length+1=top := by rw [lv]
  have a := loops hB top cut false x j (hi++lo) f true
  rw [lv',lv] at a
  change program hB top cut false x top true (f.flatMap (code (hi++lo))) = _
  rw [a]
  have gone (arr : Bool) : mark hB top cut false x top arr true=[] := by simp [mark,takeLevel,top]
  simp only [gone,ContourCut.empty_loop,inner,List.flatMap_assoc]
  exact congrArg (fun F => f.flatMap F) (funext fun t => low_tree hB top j x hi lo t)

end
end ForestJobsCut

namespace WideClippedSite
open Set PlanarExcursion RadialForests ForestConcatenation ManyExcursions
open JobStreams FilteredSteps ForestCut WindowLaw WindowProfiles SuccessfulWalk
noncomputable section

lemma slice_length {ζ : ℝ} {r d : ℕ} {hi : List ℕ} (h : hi∈slices ζ r d) : hi.length=d := by
  induction d generalizing hi with
  | zero => obtain rfl := Finset.mem_singleton.mp h; rfl
  | succ d ih =>
    obtain ⟨⟨k,t⟩,m,rfl⟩ := Finset.mem_image.mp h
    exact congrArg Nat.succ (ih (Finset.mem_product.mp m).2)

theorem outer {ζ ε : ℝ} (j t q m K : ℕ) (x : Site) (w : Path) (hw : w∈WideCompactOrigin.event ζ ε j (t+q) m K x) :
    ∃ hi∈slices ζ t q, ∃ g∈forests hi m, w∈paths (ForestJobsCut.upper (admissible (t+q)) (j+t) hi g x) 0 := by
  obtain ⟨cs,hc,f,hf,run⟩ := WideOriginStreams.forest ζ ε j (t+q) m K x w hw
  obtain ⟨hi,hh,lo,hl,rfl⟩ := ForestCut.cut t q hc
  have hilen := slice_length hh
  have lolen := (shape hl).1
  obtain ⟨valid,_⟩ := project hi lo m f hf
  refine ⟨hi,hh,_,valid,?_⟩
  have ob := run (j+lo.length) (by simp [ManyExcursions.cap] <;> omega) true
  have lv : ManyExcursions.cap j (hi++lo)=j+lo.length+hi.length+1 := by simp [ManyExcursions.cap]; omega
  rw [lv,ForestJobsCut.upper_eq] at ob
  simpa only [lolen] using ob

theorem inner {ζ ε : ℝ} (hp : 0<ζ) (j r d m K : ℕ) (hm : near ζ (r+d+1) m)
    (x : Site) (w : Path) (hw : w∈WideCompactOrigin.event ζ ε j (r+d) m K x) :
    ∃ b∈band ζ (r+1), ∃ lo∈families ζ r, ∃ f∈forests lo b,
      w∈paths (ForestJobsCut.inner (admissible (r+d)) (j+(r+d)+1) j lo f x) 0 := by
  obtain ⟨cs,hc,f,hf,run⟩ := WideOriginStreams.forest ζ ε j (r+d) m K x w hw
  obtain ⟨hi,hh,lo,hl,rfl⟩ := ForestCut.cut r d hc
  have hilen := slice_length hh
  have lolen := (shape hl).1
  obtain ⟨_,valid⟩ := project hi lo m f hf
  refine ⟨bottom hi m,(SuccessfulChain.mem_band hp (by omega)).mpr (bottom_near hh hm),lo,hl,_,valid,?_⟩
  have ob := run (j+lo.length) (by simp [ManyExcursions.cap] <;> omega) false
  have lv : ManyExcursions.cap j (hi++lo)=j+lo.length+hi.length+1 := by simp [ManyExcursions.cap]; omega
  rw [lv,ForestJobsCut.inner_eq] at ob
  simpa only [lolen,hilen,Nat.add_assoc] using ob

end
end WideClippedSite

namespace MaskedWeight
open Real Set PlanarExcursion RadialMarks LadderRoutes ReflectedLevels ReflectedWords
open RadialForests ForestWords ForestMass ForestConcatenation ManyExcursions
open JobStreams FilteredSteps ContourProgram
open scoped ENNReal
noncomputable section

def masked {B : ℝ} (hB : 4≤B) (cap cut : ℕ) (high : Bool) (j : ℕ) (b : Bool) :=
  if takeLevel high cut j then idealW hB cap j b else 1

lemma nonneg {B : ℝ} (hB : 4≤B) (cap cut : ℕ) (high : Bool) (j : ℕ) (b : Bool) : 0 ≤ masked hB cap cut high j b := by
  unfold masked; split <;> first | exact ideal_nonneg hB _ _ _ | positivity

lemma cost_le {B : ℝ} (hB : 4≤B) (cap cut : ℕ) (high : Bool) (x : Site) (j : ℕ) (arr : Bool) (bs : List Bool) :
    cost (program hB cap cut high x j arr bs) ≤ ENNReal.ofReal (1+err B)^bs.length*
      ENNReal.ofReal (product (masked hB cap cut high) j bs) := by
  let C := ENNReal.ofReal (1+err B)
  have cp : 0≤1+err B := by linarith [err_nonneg hB]
  have c1 : 1≤C := by rw [←ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [err_nonneg hB])
  induction bs generalizing j arr with
  | nil => simp [program,cost,product]
  | cons b bs ih =>
    let P := ENNReal.ofReal (product (masked hB cap cut high) (move j b) bs)
    cases keep : takeLevel high cut j with
    | false =>
      simp only [program,keep,Bool.false_eq_true,if_false,List.length_cons,product,masked,one_mul]
      apply (ih (move j b) b).trans
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ c1 (Nat.le_succ _)) bot_le
    | true =>
      let p := ENNReal.ofReal (idealW hB cap j b)
      have scaled := mul_le_mul_of_nonneg_left (ih (move j b) b) (show 0≤C*p from bot_le)
      change cost (program hB cap cut high x j arr (b::bs)) ≤ _
      rw [program,if_pos keep]
      change ENNReal.ofReal ((1+err B)*idealW hB cap j b)*cost (program hB cap cut high x (move j b) b bs) ≤ _
      rw [ENNReal.ofReal_mul cp]
      apply scaled.trans_eq
      rw [product,masked,if_pos keep,ENNReal.ofReal_mul (ideal_nonneg ..),List.length_cons,pow_succ]
      dsimp only [C,p]; ac_rfl

lemma real_bound {B : ℝ} (hB : 4≤B) (cap cut : ℕ) (high : Bool) (x : Site) (j : ℕ) (arr : Bool) (bs : List Bool)
    {d : ℝ} (hd : (bs.length:ℝ)*err B≤d) :
    cost (program hB cap cut high x j arr bs) ≤ ENNReal.ofReal (exp d*product (masked hB cap cut high) j bs) := by
  apply (cost_le hB cap cut high x j arr bs).trans
  rw [ENNReal.ofReal_mul (exp_pos _).le]
  apply mul_le_mul_of_nonneg_right _ bot_le
  have er := err_nonneg hB
  rw [←ENNReal.ofReal_pow (by linarith : 0≤1+err B)]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ (exp_le_exp.mpr hd)
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (err B)]) _

theorem forest (v : ℕ → Bool → ℝ) (j : ℕ) (cs : List ℕ) (m : ℕ) (f : List (Tree cs)) (hf : f∈forests cs m)
    (root : v (cap j cs) true=1) :
    product v (cap j cs) (bits cs f)=predicted (fun i => v (j+i) false) (fun i => v (j+i) true) cs m := by
  let s := cap j cs
  let val := value (fun i => v (j+i) false) (fun i => v (j+i) true) cs
  have child (t : Tree cs) : Eval v s (code cs t) s (val t) := by
    have h := @Eval.cons v s s (val t) true (body cs t) (by dsimp [s,cap]; omega) (Eval.tree v j cs t)
    simpa only [code,s,root,one_mul] using h
  have all := (Eval.loops (code cs) val s child f).mass
  exact all.trans (forest_value _ _ cs m f hf)

end
end MaskedWeight

namespace CutLaw
open RadialForests ForestWords ForestMass ForestConcatenation ManyExcursions WindowLaw WindowProfiles
open RadialMarks LadderRoutes ReflectedLevels ReflectedWords MaskedWeight BranchLaw BranchEntropy
open FilteredSteps JobStreams ContourProgram ForestJobsCut ForestCut
noncomputable section

def law (j : ℕ) (free : Bool) : List ℕ → ℕ → ℝ
  | [],m => if free then 1 else outward j 0 ^ m
  | b::cs,m => mass m b (outward j (b::cs).length) * law j free cs b

lemma full (j : ℕ) (cs : List ℕ) (m : ℕ) : law j false cs m=BranchLaw.law j cs m := by
  induction cs generalizing m with
  | nil => rfl
  | cons k cs ih => simp only [law,BranchLaw.law,ih]

def ideal {B : ℝ} (hB : 4≤B) (cap cut : ℕ) (high : Bool) (j : ℕ) (cs : List ℕ) (m : ℕ) :=
  predicted (fun i => masked hB cap cut high (j+i) false) (fun i => masked hB cap cut high (j+i) true) cs m

lemma evaluate {B : ℝ} (hB : 4≤B) (cap cut : ℕ) (high : Bool) (j : ℕ) (cs : List ℕ) (m : ℕ)
    (ht : j+cs.length<cap) (keep : if high then cut=j else j+cs.length≤cut) :
    (RadialForests.multiplicity cs m:ℝ)*ideal hB cap cut high j cs m=law j high cs m := by
  induction cs generalizing m with
  | nil =>
    have lt : j<cap := by simpa using ht
    cases high with
    | true =>
      change cut=j at keep; subst cut
      simp [ideal,law,RadialForests.multiplicity,predicted,masked,takeLevel]
    | false =>
      have inc : j≤cut := by simpa using keep
      simp [ideal,law,RadialForests.multiplicity,predicted,masked,takeLevel,inc,idealW,lt.ne,←BranchLaw.outward_eq hB j 0]
  | cons k cs ih =>
    have prev : if high then cut=j else j+cs.length≤cut := by cases high <;> simp_all <;> omega
    have hr := ih k (by simp at ht; omega) prev
    have allowed : takeLevel high cut (j+(k::cs).length)=true := by cases high <;> simp_all [takeLevel] <;> omega
    have eq (b) : masked hB cap cut high (j+(k::cs).length) b=ForestWalk.weight hB (j+(k::cs).length) b := by simp only [masked,allowed,if_true,idealW,if_neg ht.ne]
    unfold ideal at hr ⊢
    rw [RadialForests.multiplicity,Nat.cast_mul,predicted,eq false,eq true,BranchLaw.outward_eq hB,BranchLaw.inward_eq hB,law,←hr]
    unfold mass; ring

lemma sum_slices (ζ : ℝ) (j t q m : ℕ) :
    (∑ cs ∈ slices ζ t q, law (j+t) true cs m)=WindowSplice.upper ζ j t q m := by
  induction q generalizing m with
  | zero => simp [slices,law,WindowSplice.upper]
  | succ q ih =>
    change (∑ cs ∈ ((band ζ (t+q+1)) ×ˢ slices ζ t q).image (fun p => p.1::p.2), _)=_
    rw [Finset.sum_image (by rintro ⟨b,cs⟩ _ ⟨k,ds⟩ _ eq; exact Prod.ext (List.cons.inj eq).1 (List.cons.inj eq).2),Finset.sum_product]
    unfold WindowSplice.upper
    apply Finset.sum_congr rfl; intro b hb
    rw [←ih b,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro cs hcs
    have len : cs.length=q := by
      clear ih hb
      induction q generalizing cs with
      | zero => obtain rfl := Finset.mem_singleton.mp hcs; rfl
      | succ q ih =>
        obtain ⟨⟨k,l⟩,mem,rfl⟩ := Finset.mem_image.mp hcs
        exact congrArg Nat.succ (ih _ (Finset.mem_product.mp mem).2)
    simp only [law,List.length_cons,len,BranchLaw.outward,Nat.add_assoc]

end
end CutLaw

namespace ClippedCost
open Set Real MeasureTheory PlanarExcursion RadialForests ForestWords ForestConcatenation ManyExcursions
open FilteredSteps ForestCut WindowLaw WindowProfiles SuccessfulWalk
open MaskedWeight ReflectedLevels ReflectedWords JobStreams ContourProgram
open scoped ENNReal
noncomputable section

lemma ideal_nonneg {B : ℝ} (hB : 4≤B) (cap cut : ℕ) (high : Bool) (j : ℕ) (cs : List ℕ) (m : ℕ) :
    0≤CutLaw.ideal hB cap cut high j cs m := by
  unfold CutLaw.ideal
  induction cs generalizing m with
  | nil => exact pow_nonneg (MaskedWeight.nonneg ..) _
  | cons k cs ih => exact mul_nonneg (mul_nonneg (pow_nonneg (MaskedWeight.nonneg ..) _) (pow_nonneg (MaskedWeight.nonneg ..) _)) (ih k)

lemma inner_eq {B : ℝ} (hB : 4≤B) (cap j : ℕ) (cs : List ℕ) (f : List (Tree cs)) (x : Site) :
    let cut := j+cs.length
    ForestJobsCut.inner hB cap j cs f x = program hB cap cut false x (cut+1) true (bits cs f) := by
  dsimp only
  rw [bits,loops]
  have gone (arr : Bool) : mark hB cap (j+cs.length) false x (j+cs.length+1) arr true=[] := by simp [mark,takeLevel]
  simp only [gone,ContourCut.empty_loop,ForestJobsCut.inner]

theorem inner {B : ℝ} (hB : 4≤B) (cap j : ℕ) (cs : List ℕ) (m : ℕ) (f : List (Tree cs)) (hf : f∈forests cs m) (x : Site)
    {d : ℝ} (enough : ((2*(m+cs.sum):ℕ):ℝ)*err B≤d) :
    cost (ForestJobsCut.inner hB cap j cs f x) ≤ ENNReal.ofReal (exp d*CutLaw.ideal hB cap (j+cs.length) false j cs m) := by
  rw [inner_eq]
  let cut := j+cs.length
  let v := masked hB cap cut false
  have h := real_bound hB cap cut false x (cut+1) true (bits cs f) (by simpa [bits_length cs m f hf] using enough)
  have root : v (ManyExcursions.cap j cs) true=1 := by simp [v,masked,takeLevel,ManyExcursions.cap,cut]
  exact h.trans_eq (by rw [show cut+1=ManyExcursions.cap j cs by rfl,MaskedWeight.forest _ j cs m f hf root]; rfl)

theorem upper {B : ℝ} (hB : 4≤B) (j : ℕ) (cs : List ℕ) (m : ℕ) (f : List (Tree cs)) (hf : f∈forests cs m) (x : Site)
    {d : ℝ} (enough : ((2*(m+cs.sum):ℕ):ℝ)*err B≤d) :
    cost (ForestJobsCut.upper hB j cs f x) ≤ ENNReal.ofReal (exp d*CutLaw.ideal hB (ManyExcursions.cap j cs) j true j cs m) := by
  let top := ManyExcursions.cap j cs
  let v := masked hB top j true
  have h := real_bound hB top j true x top true (bits cs f) (by simpa [bits_length cs m f hf] using enough)
  have root : v top true=1 := by simp [v,masked,takeLevel,top,ManyExcursions.cap,idealW]
  exact h.trans_eq (by rw [show top=ManyExcursions.cap j cs by rfl,MaskedWeight.forest _ j cs m f hf root]; rfl)

end
end ClippedCost

namespace StreamFamilies
open Filter Set Real PlanarExcursion WindowLaw WindowProfiles SuccessfulWalk RadialForests
open JobStreams ForestCut WindowSplice ClippedCost
noncomputable section
open scoped ENNReal

abbrev Upper (ζ : ℝ) (t q m : ℕ) := (cs : ↥(slices ζ t q)) × ↥(forests cs.1 m)
abbrev Lower (ζ : ℝ) (r : ℕ) := (b : ↥(band ζ (r+1))) × (lo : ↥(families ζ r)) × ↥(forests lo.1 b.1)

def upJobs {B ζ : ℝ} (hB : 4≤B) {t q m : ℕ} (j : ℕ) (i : Upper ζ t q m) (x : Site) :=
  ForestJobsCut.upper hB (j+t) i.1.1 i.2.1 x

def lowJobs {B ζ : ℝ} (hB : 4≤B) {r : ℕ} (cap j : ℕ) (i : Lower ζ r) (x : Site) :=
  ForestJobsCut.inner hB cap j i.2.1.1 i.2.2.1 x

def upWeight {B ζ : ℝ} (hB : 4≤B) {t q m : ℕ} (j : ℕ) (i : Upper ζ t q m) :=
  CutLaw.ideal hB (ManyExcursions.cap (j+t) i.1.1) (j+t) true (j+t) i.1.1 m

def lowWeight {B ζ : ℝ} (hB : 4≤B) {r : ℕ} (cap j : ℕ) (i : Lower ζ r) :=
  CutLaw.ideal hB cap (j+i.2.1.1.length) false j i.2.1.1 i.1.1

lemma sum_up {B : ℝ} (hB : 4≤B) (ζ : ℝ) (j t q m : ℕ) :
    (∑ i : Upper ζ t q m, upWeight hB j i)=WindowSplice.upper ζ j t q m := by
  classical
  rw [←CutLaw.sum_slices,Fintype.sum_sigma]
  unfold upWeight
  rw [←Finset.sum_coe_sort (s:=slices ζ t q)]
  apply Finset.sum_congr rfl; intro cs hc
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,forest_count]
  exact CutLaw.evaluate _ _ _ true _ _ _ (by unfold ManyExcursions.cap; omega) rfl

lemma sum_low {B : ℝ} (hB : 4≤B) (ζ : ℝ) (j cap r : ℕ) (hc : j+r<cap) :
    (∑ i : Lower ζ r, lowWeight hB cap j i)=∑ b ∈ band ζ (r+1), success ζ j r b := by
  classical
  rw [Fintype.sum_sigma]
  rw [←Finset.sum_coe_sort (s:=band ζ (r+1))]
  apply Finset.sum_congr rfl; intro b hb
  rw [←sum_law,Fintype.sum_sigma,←Finset.sum_coe_sort (s:=families ζ r)]
  apply Finset.sum_congr rfl; intro cs hcs
  simp only [lowWeight,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,forest_count]
  rw [←CutLaw.full]
  exact CutLaw.evaluate _ _ _ false _ _ _ (by rw [(shape cs.2).1]; exact hc) le_rfl

lemma budget_mono (ζ : ℝ) : Monotone (budget ζ) := monotone_nat_of_le_succ (fun n => by simp [budget])

lemma slice_bound {ζ : ℝ} (t q : ℕ) {cs : List ℕ} (hc : cs∈slices ζ t q) : cs.sum≤budget ζ (t+q) := by
  classical
  induction q generalizing cs with
  | zero => obtain rfl := Finset.mem_singleton.mp hc; simp
  | succ q ih =>
    obtain ⟨⟨k,tail⟩,ok,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hk,ht⟩ := Finset.mem_product.mp ok
    have kmax := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
    exact Nat.add_le_add kmax (ih ht)

lemma inner_budget {ζ : ℝ} (r n : ℕ) (hn : r<n) (i : Lower ζ r) : i.1.1+i.2.1.1.sum≤budget ζ n := by
  classical
  have bm := (Finset.mem_Icc.mp (Finset.mem_filter.mp i.1.2).1).2
  have rest := (shape i.2.1.2).2
  exact (show i.1.1+i.2.1.1.sum≤budget ζ (r+1) from Nat.add_le_add bm rest).trans (budget_mono ζ hn)

end
end StreamFamilies

namespace ThreeRegions
open Set MeasureTheory PlanarExcursion JobStreams StationJobs StreamStep
open scoped ENNReal
noncomputable section

def inside (g : JobStreams.Task) (A : Set Site) :=
  (∀ z, g.region.inside z → z∈A) ∧
  ∀ z, g.region.ready z → ∀ (i : ℕ × Site) (w : Path), w∈WalkRestart.past i.1 ⁻¹' g.job.body z i →
    ∀ t ≤ i.1, S z t w∈A

def confined (gs : List JobStreams.Task) (A : Set Site) := ∀ g∈gs, inside g A

theorem product (a b c : List JobStreams.Task) (A B C : Set Site) (ha : confined a A) (hb : confined b B) (hc : confined c C)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) (z : Site) :
    μ (paths a z ∩ paths b z ∩ paths c z) ≤ cost a*cost b*cost c := by
  let Q : Queues (Fin 3) := ![a,b,c]
  let F : Fin 3 → Set Site := ![A,B,C]
  have conf (i : Fin 3) : confined (Q i) (F i) := by fin_cases i <;> first | exact ha | exact hb | exact hc
  have dis (i k : Fin 3) (ne : i≠k) : Disjoint (F i) (F k) := by
    fin_cases i <;> fin_cases k <;> first | exact (ne rfl).elim | exact ab | exact ac | exact bc | exact ab.symm | exact ac.symm | exact bc.symm
  have compat : compatible Q := by
    intro i k ne g hg h hh
    have l := conf i g hg
    have r := conf k h hh
    have d := Set.disjoint_left.mp (dis i k ne)
    exact ⟨fun z hz j w body t ht hit => d (l.2 z hz j w body t ht) (r.1 _ hit),
      fun z a b => d (l.1 _ a) (r.1 _ b)⟩
  have sub : paths a z ∩ paths b z ∩ paths c z ⊆ JobStreams.all Q z := by
    rintro w ⟨⟨x,y⟩,v⟩
    apply Set.mem_iInter.mpr; intro i; fin_cases i <;> first | exact x | exact y | exact v
  apply (measure_mono sub).trans ((ManyStations.product_bound Q compat z).trans_eq ?_)
  simp [ManyStations.total,Q,Fin.prod_univ_succ,mul_assoc]

end
end ThreeRegions

namespace StreamRegions
open Set MeasureTheory PlanarExcursion FirstStation StationJobs JobStreams ExteriorStep StepReach ThreeRegions
open RadialMarks FactorialLadder LadderRoutes ReflectedLevels ReflectedWords
open PointHitting (length length_sub_le)
open RadialForests ForestConcatenation ForestJobsCut FilteredSteps
noncomputable section

def outer (B : ℝ) (cut : ℕ) (x : Site) : Set Site := {z | start B cut-1 ≤ length (z-x)}
def inner (B : ℝ) (cut : ℕ) (x : Site) : Set Site := {z | length (z-x) ≤ start B (cut+1)+1}

lemma selected {B : ℝ} (hB : 4≤B) (cap cut : ℕ) (high : Bool) (x : Site) (s : ℕ) (arr : Bool) (bs : List Bool)
    (g : JobStreams.Task) (hg : g∈program hB cap cut high x s arr bs) :
    ∃ j ar b, takeLevel high cut j=true ∧ g=task hB cap j ar b x := by
  induction bs generalizing s arr with
  | nil => simp [program] at hg
  | cons b bs ih =>
    cases keep : takeLevel high cut s with
    | false => exact ih _ _ (by simpa [program,keep] using hg)
    | true =>
      rcases (List.mem_cons.mp (show g∈task hB cap s arr b x::program hB cap cut high x (move s b) b bs by simpa [program,keep] using hg)) with eq|next
      · exact ⟨s,arr,b,keep,eq⟩
      · exact ih _ _ next

lemma upper_job {B : ℝ} (hB : 4≤B) (cap cut j : ℕ) (hi : cut<j) (ar b : Bool) (x : Site) :
    inside (task hB cap j ar b x) (outer B cut x) := by
  have c : start B cut ≤ radius B (j+1) := BoundedBody.radius_mono (by linarith) (by omega : cut+2≤j+1)
  have d : start B cut ≤ start B j := BoundedBody.radius_mono (by linarith) (by omega : cut+2≤j+2)
  constructor
  · intro z hz; exact (sub_le_sub_right d 1).trans (gate_lower _ _ _ _ hz)
  · intro z _ i w hw t ht
    have done := (StoppedWord.label_iff hB cap j [b] x z i w).mp hw
    obtain ⟨l,rc,k,tail,eq⟩ := done
    change (k,i.2-x)=(0,l.2) at tail
    have zero : k=0 := (Prod.mk.inj tail).1
    have lower := floor hB cap j b (z-x) w l rc t (by omega)
    change _ ≤ length (S z t w-x); rw [←ForestStation.shift]
    exact (sub_le_sub_right c 1).trans lower

lemma lower_job {B : ℝ} (hB : 4≤B) (cap cut j : ℕ) (hc : cut<cap) (lo : j≤cut) (ar b : Bool) (x : Site) :
    inside (task hB cap j ar b x) (inner B cut x) := by
  have c : radius B (j+3) ≤ start B (cut+1) := BoundedBody.radius_mono (by linarith) (by omega : j+3≤cut+1+2)
  have d : start B j ≤ start B (cut+1) := BoundedBody.radius_mono (by linarith) (by omega : j+2≤cut+1+2)
  constructor
  · intro z hz; exact (gate_upper _ _ _ _ hz).trans (add_le_add d (le_refl 1))
  · intro z _ i w hw t ht
    obtain ⟨l,rc,k,tail,eq⟩ := (StoppedWord.label_iff hB cap j [b] x z i w).mp hw
    change (k,i.2-x)=(0,l.2) at tail
    have zero : k=0 := (Prod.mk.inj tail).1
    have rr : w∈WalkRestart.past l.1 ⁻¹' LevelTrace.label (hop B hB (j+1) (by omega) b) (z-x) l := by simpa [record,show j≠cap by omega] using rc
    obtain ⟨⟨_,pre⟩,endAt,sh⟩ := LevelTrace.label_iff.mp rr
    change length (S z t w-x) ≤ _
    rw [←ForestStation.shift]
    by_cases first : t<l.1
    · have p := (pre t first).2; change length (S (z-x) t w)<radius B (j+3) at p; linarith
    · have eqT : t=l.1 := by omega
      rw [eqT,endAt]
      have dest : LevelTrace.dest (hop B hB (j+1) (by omega) b) ≤ radius B (j+3) := by
        cases b with
        | false => exact le_rfl
        | true => exact BoundedBody.radius_mono (by linarith) (by omega : j+1≤j+3)
      exact sh.2.trans (add_le_add (dest.trans c) (le_refl 1))

theorem upper_confined {B : ℝ} (hB : 4≤B) (cut : ℕ) (hi : List ℕ) (f : List (Tree hi)) (x : Site) :
    confined (ForestJobsCut.upper hB cut hi f x) (outer B cut x) := by
  intro g hg
  obtain ⟨j,ar,b,h,rfl⟩ := selected hB _ cut true x _ _ _ g hg
  exact upper_job hB _ cut j (by simpa [takeLevel] using h) ar b x

theorem inner_confined {B : ℝ} (hB : 4≤B) (cap j : ℕ) (lo : List ℕ) (hc : j+lo.length<cap) (f : List (Tree lo)) (x : Site) :
    confined (ForestJobsCut.inner hB cap j lo f x) (inner B (j+lo.length) x) := by
  intro g hg
  obtain ⟨t,_,mem⟩ := List.mem_flatMap.mp hg
  obtain ⟨k,ar,b,h,rfl⟩ := selected hB cap _ false x _ _ _ g mem
  exact lower_job hB _ _ _ hc (by simpa [takeLevel] using h) ar b x

lemma disjoint_inner (B : ℝ) (a : ℕ) (x y : Site) (d : 2*(start B (a+1)+1)<length (x-y)) :
    Disjoint (inner B a x) (inner B a y) := by
  apply Set.disjoint_left.mpr; intro z h k
  have tri := length_sub_le (z-y) (z-x)
  rw [show z-y-(z-x)=x-y by abel] at tri
  change length (z-x)≤_ at h; change length (z-y)≤_ at k; linarith

lemma disjoint_outer (B : ℝ) (a t : ℕ) (x y : Site) (d : start B (a+1)+1+length (x-y)<start B t-1) :
    Disjoint (outer B t x) (inner B a y) := by
  apply Set.disjoint_left.mpr; intro z h k
  have tri := length_sub_le (z-y) (x-y)
  rw [show z-y-(x-y)=z-x by abel] at tri
  change start B t-1 ≤ length (z-x) at h; change length (z-y) ≤ _ at k; linarith

end
end StreamRegions

namespace ThreeWeight
open Set MeasureTheory PlanarExcursion JobStreams ThreeRegions
open scoped ENNReal
noncomputable section

theorem bound {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    (Q : ι → List JobStreams.Task) (U : κ → List JobStreams.Task) (V : τ → List JobStreams.Task)
    (a : ι → ℝ) (b : κ → ℝ) (c : τ → ℝ)
    (an : ∀ i, 0≤a i) (bn : ∀ i, 0≤b i) (cn : ∀ i, 0≤c i)
    (qa : ∀ i, cost (Q i) ≤ ENNReal.ofReal (a i)) (ub : ∀ i, cost (U i) ≤ ENNReal.ofReal (b i)) (vc : ∀ i, cost (V i) ≤ ENNReal.ofReal (c i))
    (A B C : Set Site) (sq : ∀ i, confined (Q i) A) (su : ∀ i, confined (U i) B) (sv : ∀ i, confined (V i) C)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) (E : Set Path) (z : Site)
    (inc : ∀ w∈E, ∃ i k l, w∈paths (Q i) z ∧ w∈paths (U k) z ∧ w∈paths (V l) z) :
    μ.real E ≤ (∑ i, a i)*(∑ k, b k)*(∑ l, c l) := by
  classical
  let F (i : ι × κ × τ) := paths (Q i.1) z ∩ paths (U i.2.1) z ∩ paths (V i.2.2) z
  have sub : E ⊆ ⋃ i, F i := by
    intro w hw; obtain ⟨i,k,l,hi,hk,hl⟩ := inc w hw
    exact Set.mem_iUnion.mpr ⟨(i,k,l),⟨hi,hk⟩,hl⟩
  have term (i : ι × κ × τ) : μ.real (F i) ≤ a i.1*b i.2.1*c i.2.2 := by
    have p := product _ _ _ _ _ _ (sq i.1) (su i.2.1) (sv i.2.2) ab ac bc z
    have h := p.trans (mul_le_mul' (mul_le_mul' (qa i.1) (ub i.2.1)) (vc i.2.2))
    exact (ENNReal.toReal_mono (by finiteness) h).trans_eq (by simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (an _),ENNReal.toReal_ofReal (bn _),ENNReal.toReal_ofReal (cn _)])
  calc
    _ ≤ μ.real (⋃ i, F i) := measureReal_mono sub
    _ ≤ ∑ i, μ.real (F i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ i : ι × κ × τ, a i.1*b i.2.1*c i.2.2 := Finset.sum_le_sum fun i _ => term i
    _ = _ := by simp only [Fintype.sum_prod_type,←Finset.mul_sum,←Finset.sum_mul,mul_assoc]

end
end ThreeWeight

namespace WideIntermediateJoint
open Set Real MeasureTheory PlanarExcursion WindowLaw WindowProfiles SuccessfulWalk RadialForests
open JobStreams ForestCut StreamFamilies StreamRegions
open PointHitting (length)
open scoped ENNReal
noncomputable section

theorem upper {ζ ε : ℝ} (hp : 0<ζ) (j r t q m K : ℕ) (hr : r<t+q)
    (hm : near ζ (t+q+1) m) (x y : Site)
    (far : 2*(LadderRoutes.start (base (t+q)) (j+r+1)+1)<length (x-y))
    (buffer : LadderRoutes.start (base (t+q)) (j+r+1)+1+length (x-y)<LadderRoutes.start (base (t+q)) (j+t)-1) :
    let n := t+q
    let d := ((2*(m+budget ζ n):ℕ):ℝ)*ReflectedLevels.err (base n)
    let L := ∑ b ∈ band ζ (r+1), success ζ j r b
    μ.real (WideCompactOrigin.event ζ ε j n m K x ∩ WideCompactOrigin.event ζ ε j n m K y) ≤
      exp (3*d)*WindowSplice.upper ζ j t q m * L^2 := by
  classical
  let n := t+q
  let B := base n
  let hB : 4≤B := admissible n
  let cap := j+n+1
  let d := ((2*(m+budget ζ n):ℕ):ℝ)*ReflectedLevels.err B
  let U := Upper ζ t q m
  let I := Lower ζ r
  let Q (i : U) := upJobs hB j i x
  let P (z : Site) (i : I) := lowJobs hB cap j i z
  let a (i : U) := exp d*upWeight hB j i
  let b (i : I) := exp d*lowWeight hB cap j i
  let A := StreamRegions.outer B (j+t) x
  let C (u : Site) := StreamRegions.inner B (j+r) u
  have upperConf (i : U) : ThreeRegions.confined (Q i) A := upper_confined hB (j+t) i.1.1 i.2.1 x 
  have innerConf (z : Site) (i : I) : ThreeRegions.confined (P z i) (C z) := by
    have l := (shape i.2.1.2).1
    change ThreeRegions.confined (ForestJobsCut.inner hB cap j i.2.1.1 i.2.2.1 z) (StreamRegions.inner B (j+r) z)
    apply (congrArg (fun k => ThreeRegions.confined (ForestJobsCut.inner hB cap j i.2.1.1 i.2.2.1 z) (StreamRegions.inner B (j+k) z)) l).mp
    exact inner_confined hB cap j i.2.1.1 (by dsimp [cap,n]; omega) i.2.2.1 z
  have errPos := ReflectedLevels.err_nonneg hB
  have costU (i : U) : cost (Q i) ≤ ENNReal.ofReal (a i) := by
    apply ClippedCost.upper _ _ _ _ _ i.2.2
    apply mul_le_mul_of_nonneg_right _ errPos
    exact_mod_cast (show 2*(m+i.1.1.sum) ≤ 2*(m+budget ζ n) by have := slice_bound t q i.1.2; dsimp [n]; omega)
  have costI (z : Site) (i : I) : cost (P z i) ≤ ENNReal.ofReal (b i) := by
    apply ClippedCost.inner _ _ _ _ _ _ i.2.2.2
    apply mul_le_mul_of_nonneg_right _ errPos
    exact_mod_cast (show 2*(i.1.1+i.2.1.1.sum) ≤ 2*(m+budget ζ n) by have := inner_budget r n hr i; omega)
  have lowObs (z : Site) (w : Path) (hw : w∈WideCompactOrigin.event ζ ε j n m K z) : ∃ i : I, w∈paths (P z i) 0 := by
    have eq : r+(n-r)=n := Nat.add_sub_of_le hr.le
    obtain ⟨l,hl,cs,hcs,f,hf,ob⟩ := WideClippedSite.inner hp j r (n-r) m K (by rwa [eq]) z w (by rwa [eq])
    refine ⟨⟨⟨l,hl⟩,⟨cs,hcs⟩,⟨f,hf⟩⟩,?_⟩
    change w∈paths (ForestJobsCut.inner (admissible n) (j+n+1) j cs f z) 0
    rwa [eq] at ob
  have same : Disjoint A (C x) := by
    apply disjoint_outer
    rw [sub_self,GlobalPassages.length_zero]; linarith [PointHitting.length_nonneg (x-y)]
  have ac : Disjoint A (C y) := disjoint_outer _ _ _ _ _ buffer
  have bc : Disjoint (C x) (C y) := disjoint_inner _ _ _ _ far
  let E := WideCompactOrigin.event ζ ε j n m K x ∩ WideCompactOrigin.event ζ ε j n m K y
  have inc (w : Path) (hw : w∈E) : ∃ i k l, w∈paths (Q i) 0 ∧ w∈paths (P x k) 0 ∧ w∈paths (P y l) 0 := by
    obtain ⟨cs,hcs,f,hf,ho⟩ := WideClippedSite.outer j t q m K x w hw.1
    obtain ⟨k,hk⟩ := lowObs x w hw.1
    obtain ⟨l,hl⟩ := lowObs y w hw.2
    exact ⟨⟨⟨cs,hcs⟩,⟨f,hf⟩⟩,k,l,ho,hk,hl⟩
  have nn (i : U) : 0≤a i := mul_nonneg (exp_pos _).le (ClippedCost.ideal_nonneg ..)
  have nn' (i : I) : 0≤b i := mul_nonneg (exp_pos _).le (ClippedCost.ideal_nonneg ..)
  have h := ThreeWeight.bound Q (P x) (P y) a b b nn nn' nn' costU (costI x) (costI y) A (C x) (C y)
    upperConf (innerConf x) (innerConf y) same ac bc E 0 inc
  have ua : (∑ i : U, a i)=exp d*WindowSplice.upper ζ j t q m := by rw [←sum_up hB,Finset.mul_sum]
  have ub : (∑ i : I, b i)=exp d*∑ k ∈ band ζ (r+1), success ζ j r k := by rw [←sum_low hB ζ j cap r (by dsimp [cap,n]; omega),Finset.mul_sum]
  apply h.trans_eq
  rw [ua,ub]
  change _=exp (3*d)*WindowSplice.upper ζ j t q m*_
  rw [show exp (3*d)=(exp d)^3 by simpa using exp_nat_mul d 3]; ring

end
end WideIntermediateJoint

namespace WideInnerJoint
open Set Real MeasureTheory PlanarExcursion WindowLaw WindowProfiles SuccessfulWalk RadialForests
open JobStreams ForestCut StreamFamilies StreamRegions
open PointHitting (length)
open scoped ENNReal
noncomputable section

theorem upper {ζ ε : ℝ} (hp : 0<ζ) (j r n m K : ℕ) (hr : r<n) (hm : near ζ (n+1) m) (x y : Site)
    (far : 2*(LadderRoutes.start (base n) (j+r+1)+1)<length (x-y)) :
    let d := ((2*(m+budget ζ n):ℕ):ℝ)*ReflectedLevels.err (base n)
    let L := ∑ b ∈ band ζ (r+1), success ζ j r b
    μ.real (WideCompactOrigin.event ζ ε j n m K x ∩ WideCompactOrigin.event ζ ε j n m K y) ≤ exp (2*d)*L^2 := by
  classical
  let B := base n
  let hB : 4≤B := admissible n
  let cap := j+n+1
  let d := ((2*(m+budget ζ n):ℕ):ℝ)*ReflectedLevels.err B
  let I := Lower ζ r
  let P (z : Site) (i : I) := lowJobs hB cap j i z
  let b (i : I) := exp d*lowWeight hB cap j i
  let C (u : Site) := StreamRegions.inner B (j+r) u
  have innerConf (z : Site) (i : I) : ThreeRegions.confined (P z i) (C z) := by
    have l := (shape i.2.1.2).1
    apply (congrArg (fun k => ThreeRegions.confined (ForestJobsCut.inner hB cap j i.2.1.1 i.2.2.1 z) (StreamRegions.inner B (j+k) z)) l).mp
    exact inner_confined hB cap j i.2.1.1 (by dsimp [cap]; omega) i.2.2.1 z
  have costI (z : Site) (i : I) : cost (P z i) ≤ ENNReal.ofReal (b i) := by
    apply ClippedCost.inner _ _ _ _ _ _ i.2.2.2
    apply mul_le_mul_of_nonneg_right _ (ReflectedLevels.err_nonneg hB)
    exact_mod_cast (show 2*(i.1.1+i.2.1.1.sum) ≤ 2*(m+budget ζ n) by have := inner_budget r n hr i; omega)
  have lowObs (z : Site) (w : Path) (hw : w∈WideCompactOrigin.event ζ ε j n m K z) : ∃ i : I, w∈paths (P z i) 0 := by
    have eq : r+(n-r)=n := Nat.add_sub_of_le hr.le
    obtain ⟨l,hl,cs,hcs,f,hf,ob⟩ := WideClippedSite.inner hp j r (n-r) m K (by rwa [eq]) z w (by rwa [eq])
    refine ⟨⟨⟨l,hl⟩,⟨cs,hcs⟩,⟨f,hf⟩⟩,?_⟩
    change w∈paths (ForestJobsCut.inner (admissible n) (j+n+1) j cs f z) 0
    rwa [eq] at ob
  let E := WideCompactOrigin.event ζ ε j n m K x ∩ WideCompactOrigin.event ζ ε j n m K y
  let Q := fun _ : Unit => ([] : List JobStreams.Task)
  have nn (i : I) : 0≤b i := mul_nonneg (exp_pos _).le (ClippedCost.ideal_nonneg ..)
  have h := ThreeWeight.bound Q (P x) (P y) (fun _ => 1) b b (fun _ => zero_le_one) nn nn (by simp [Q,cost]) (costI x) (costI y) ∅ (C x) (C y)
    (by simp [ThreeRegions.confined,Q]) (innerConf x) (innerConf y) (by simp) (by simp) (disjoint_inner _ _ _ _ far) E 0 (by
      intro w hw; obtain ⟨k,hk⟩ := lowObs x w hw.1; obtain ⟨l,hl⟩ := lowObs y w hw.2; exact ⟨(),k,l,trivial,hk,hl⟩)
  have ub : (∑ i : I, b i)=exp d*∑ k ∈ band ζ (r+1), success ζ j r k := by rw [←sum_low hB ζ j cap r (by dsimp [cap]; omega),Finset.mul_sum]
  apply h.trans_eq
  rw [ub]
  change _=exp (2*d)*_
  rw [show exp (2*d)=(exp d)^2 by simpa using exp_nat_mul d 2]; simp; ring

end
end WideInnerJoint

namespace BandGeometry
open Real Filter Set RadialMarks FactorialLadder LadderRoutes SuccessfulChain BranchScaling
open scoped Topology
noncomputable section

def bandR (B : ℝ) (r : ℕ) := 3*(start B (r+1)+1)

lemma triple {B : ℝ} (hB : 4≤B) (r : ℕ) : start B (r+1)+1+bandR B (r+1) < start B (r+3)-1 := by
  have gap := FactorialLadder.gap hB (show 1 ≤ r+3 by omega)
  change start B (r+1)+1 < start B (r+2) at gap
  have large := FactorialLadder.base_le (by linarith : 0≤B) (r+4)
  have fac := FactorialLadder.next B (r+4)
  change start B (r+3)=start B (r+2)*_ at fac
  have a : 2 ≤ ((r+4:ℕ):ℝ)+1 := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) r]
  have high := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) a 3
  change B ≤ start B (r+2) at large
  have mult := mul_le_mul_of_nonneg_left high (by linarith : 0 ≤ start B (r+2))
  change _+3*(start B (r+2)+1)<_; rw [fac]; norm_num at mult; push_cast; linarith

lemma min_sep {B : ℝ} (hB : 4≤B) (r : ℕ) : 2*(start B (r+1)+1) < bandR B r := by
  have p := FactorialLadder.base_le (by linarith : 0≤B) (r+3)
  change B ≤ start B (r+1) at p; unfold bandR; linarith

lemma F_mono : Monotone F := by
  intro m n h; exact log_le_log (by exact_mod_cast Nat.factorial_pos m) (by exact_mod_cast Nat.factorial_le h)

lemma log_le {a n : ℕ} (ap : 0<a) (an : a≤n+4) : L a ≤ L (n+4) :=
  log_le_log (by exact_mod_cast ap) (by exact_mod_cast an)

lemma three_log (r t n : ℕ) (rt : r≤t) (tn : t≤n) (td : t≤r+3) : F t-F r≤3*L (n+4) := by
  have b := F_mono td
  rw [show r+3=(r+2)+1 by omega,F_succ,show r+2=(r+1)+1 by omega,F_succ,F_succ] at b
  linarith [log_le (by omega : 0<r+1) (by omega : r+1≤n+4),log_le (by omega : 0<r+2) (by omega : r+2≤n+4),log_le (by omega : 0<r+3) (by omega : r+3≤n+4)]

lemma exponent {ζ η : ℝ} (hp : 0<ζ) (he : 0<η) (small : η≤1) (hz : ζ+η≤6) (r t n : ℕ)
    (rp : 0<r) (rt : r≤t) (tn : t≤n) (td : t≤r+3) :
    exp (2*η*L r+(ζ+η)*(F t-F r+(F n-F r))) ≤ (((n+4:ℕ):ℝ))^20*((n.factorial:ℝ)/r.factorial)^6 := by
  have logp : 0≤L (n+4) := log_nonneg (by exact_mod_cast (show 1≤n+4 by omega))
  have lr : 0≤L r := log_nonneg (by exact_mod_cast (show 1≤r by omega))
  have d := three_log r t n rt tn td
  have D := F_mono (rt.trans tn)
  have base := F_mono rt
  have a := mul_le_mul_of_nonneg_right small lr
  have b := mul_le_mul_of_nonneg_right hz (by linarith : 0≤F t-F r+(F n-F r))
  have cmp : 2*η*L r+(ζ+η)*(F t-F r+(F n-F r)) ≤ 20*L (n+4)+6*(F n-F r) := by
    linarith [log_le rp (by omega : r≤n+4)]
  apply (exp_le_exp.mpr cmp).trans_eq
  rw [exp_add]
  have nr : exp (L (n+4))=((n+4:ℕ):ℝ) := exp_log (by positivity)
  have dr : exp (F n-F r)=(n.factorial:ℝ)/r.factorial := by rw [exp_sub,F,F,exp_log (by positivity),exp_log (by positivity)]
  rw [show exp (20*L (n+4))=exp (L (n+4))^20 by simpa using exp_nat_mul (L (n+4)) 20,nr,
    show exp (6*(F n-F r))=exp (F n-F r)^6 by simpa using exp_nat_mul (F n-F r) 6,dr]

end
end BandGeometry

namespace WindowGain
open Filter Set Real WindowLaw WindowSum WindowProfiles SuccessfulChain BranchEntropy BranchScaling WindowSplice
open scoped Topology
noncomputable section

private lemma mn (j n a b : ℕ) : 0 ≤ mass a b (BranchLaw.outward j n) := by
  have r := bias_range j n
  unfold mass; positivity [r.1,sub_nonneg.mpr r.2.le]

theorem transport {ζ η : ℝ} (hp : 0<ζ) (he : 0<η) (j : ℕ) :
    ∃ r₀ : ℕ, ∀ r≥r₀, ∀ u, near ζ (r+1) u → ∀ (d a : ℕ), near ζ (r+d+1) a →
      success ζ j r u*exp (-η*L r-(ζ+η)*(F (r+d)-F r)) ≤ success ζ j (r+d) a := by
  classical
  obtain ⟨r₀,start⟩ := eventually_atTop.mp ((comparable hp he j).and (WindowSum.bounds hp he j))
  refine ⟨r₀,?_⟩
  intro r hr u hu d
  induction d with
  | zero =>
    intro a ha
    have v := (start r hr).1 u a hu ha
    simp only [Nat.add_zero,sub_self,mul_zero,sub_zero,neg_mul,exp_neg]
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ (exp_pos _)).mpr (by simpa [mul_comm] using v)
  | succ d ih =>
    intro a ha
    let k := r+d+1
    let U := success ζ j r u*exp (-η*L r-(ζ+η)*(F (r+d)-F r))
    have nn : 0≤U := mul_nonneg (SuccessfulChain.nonneg ..) (exp_pos _).le
    have row := ((start k (by dsimp [k]; omega)).2 a ha).1
    have low : weight ζ j k a*U ≤ success ζ j (r+(d+1)) a := by
      change (∑ b ∈ band ζ k, mass a b (BranchLaw.outward j k))*U ≤ ∑ b ∈ band ζ k, _
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum; intro b hb
      exact mul_le_mul_of_nonneg_left (ih b (Finset.mem_filter.mp hb).2) (mn ..)
    have lhs := (mul_le_mul_of_nonneg_right row nn).trans low
    apply le_trans (le_of_eq ?_) lhs
    dsimp only [U,k]
    rw [show r+(d+1)=r+d+1 by omega,F_succ]
    rw [mul_left_comm,←exp_add]
    congr 2
    ring

theorem comparison {ζ η : ℝ} (hp : 0<ζ) (he : 0<η) (j : ℕ) :
    ∃ r₀ : ℕ, ∀ r≥r₀, ∀ u v, near ζ (r+1) u → near ζ (r+1) v →
      ∀ (p q m : ℕ), near ζ (r+p+q+1) m →
        upper ζ j (r+p) q m*success ζ j r u*success ζ j r v ≤
        exp (2*η*L r+(ζ+η)*(F (r+p)-F r + (F (r+p+q)-F r)))*(success ζ j (r+p+q) m)^2 := by
  obtain ⟨r₀,bound⟩ := transport hp he j
  refine ⟨r₀,?_⟩
  intro r hr u v hu hv p q m hm
  let h := success ζ j (r+p+q) m
  let x := success ζ j r u
  let y := success ζ j r v
  let A := -η*L r-(ζ+η)*(F (r+p)-F r)
  let B := -η*L r-(ζ+η)*(F (r+p+q)-F r)
  let U := upper ζ j (r+p) q m
  have s : U*(x*exp A)≤h := factor hp j (r+p) q _ (fun a ha => bound r hr u hu p a ha) m hm
  have t : y*exp B ≤ h := by simpa [y,h,B,Nat.add_assoc] using bound r hr v hv (p+q) m (by simpa [Nat.add_assoc] using hm)
  have both := mul_le_mul s t (mul_nonneg (SuccessfulChain.nonneg ..) (exp_pos _).le) (SuccessfulChain.nonneg ..)
  have e : (U*x*y)*exp (A+B) ≤ h^2 := by rw [exp_add,pow_two]; calc
    _ = (U*(x*exp A))*(y*exp B) := by ring
    _ ≤ _ := both
  have raw := mul_le_mul_of_nonneg_right e (exp_pos (-(A+B))).le
  rw [mul_assoc,←exp_add,add_neg_cancel,exp_zero,mul_one] at raw
  change U*x*y ≤ _*h^2
  apply raw.trans_eq
  rw [mul_comm]; congr 2
  dsimp [A,B]; ring

end
end WindowGain

namespace ProfileSummation
open Real Filter Set WindowLaw WindowProfiles WindowSplice SuccessfulChain BranchScaling
open scoped Topology
noncomputable section

theorem rows {ζ η : ℝ} (hp : 0<ζ) (he : 0<η) (j : ℕ) :
    ∃ r₀ : ℕ, ∀ r≥r₀, ∀ t≥r, ∀ n≥t, ∀ m, near ζ (n+1) m →
      let H := success ζ j n m
      let L := ∑ b ∈ band ζ (r+1), success ζ j r b
      upper ζ j t (n-t) m*L^2 ≤ ((band ζ (r+1)).card:ℝ)^2 *
        exp (2*η*BranchScaling.L r+(ζ+η)*(F t-F r+(F n-F r)))*H^2 := by
  obtain ⟨r₀,bnd⟩ := WindowGain.comparison hp he j
  refine ⟨r₀,?_⟩
  intro r hr t rt n tn m hm
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le tn
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le rt
  dsimp only
  let A := band ζ (r+1)
  let h (a : ℕ) := success ζ j r a
  let U := upper ζ j (r+p) q m
  let c := exp (2*η*BranchScaling.L r+(ζ+η)*(F (r+p)-F r+(F (r+p+q)-F r)))*(success ζ j (r+p+q) m)^2
  have each (a) (ha : a∈A) (b) (hb : b∈A) : U*h a*h b ≤ c := bnd r hr a b
    ((SuccessfulChain.mem_band hp (by omega)).mp ha) ((SuccessfulChain.mem_band hp (by omega)).mp hb) p q m hm
  rw [Nat.add_sub_cancel_left]
  calc
    _ = ∑ a ∈ A, ∑ b ∈ A, U*h a*h b := by simp only [pow_two,←Finset.mul_sum,←Finset.sum_mul,mul_assoc]; rfl
    _ ≤ ∑ _a ∈ A, ∑ _b ∈ A, c := Finset.sum_le_sum fun a ha => Finset.sum_le_sum (each a ha)
    _ = _ := by simp [c,A,pow_two]; ring

end
end ProfileSummation

namespace WideBandPair
open Filter Set MeasureTheory Real PlanarExcursion WindowLaw WindowProfiles SuccessfulWalk BandGeometry
open BranchScaling SuccessfulChain
open PointHitting (length)
open scoped Topology
noncomputable section

theorem upper {ζ ε : ℝ} (hp : 0<ζ) (hz : ζ<6) (K : ℕ) (a : ℕ → ℕ)
    (hw : ∀ᶠ n in atTop, near ζ (n+1) (a n)) :
    ∃ r₀ : ℕ, ∀ᶠ n in atTop, ∀ r, r₀≤r → r<n → ∀ x y : Site,
      bandR (base n) r ≤ length (x-y) → length (x-y)<bandR (base n) (r+1) →
      μ.real (WideCompactOrigin.event ζ ε 0 n (a n) K x ∩ WideCompactOrigin.event ζ ε 0 n (a n) K y) ≤
        18*((n+4:ℕ):ℝ)^22*((n.factorial:ℝ)/r.factorial)^6*(success ζ 0 n (a n))^2 := by
  let η := min 1 ((6-ζ)/2)
  have ep : 0<η := lt_min (by norm_num) (by linarith)
  have et : η≤1 := min_le_left _ _
  have eh : ζ+η≤6 := by have h : η≤(6-ζ)/2 := min_le_right _ _; linarith
  obtain ⟨k,row⟩ := ProfileSummation.rows hp ep 0
  let d (n : ℕ) := ((2*(a n+budget ζ n):ℕ):ℝ)*ReflectedLevels.err (base n)
  have dl : Tendsto d atTop (𝓝 0) := SuccessfulWalk.small hp a hw
  have el : Tendsto (fun n => exp (3*d n)) atTop (𝓝 1) := by simpa [Function.comp_def] using continuous_exp.continuousAt.tendsto.comp ((tendsto_const_nhds (x:=(3:ℝ))).mul dl)
  refine ⟨k+1,?_⟩
  filter_upwards [hw,el.eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num))] with n root er r hr rn x y lo hi
  let t := min n (r+3)
  let H := success ζ 0 n (a n)
  let Z := ∑ b ∈ band ζ (r+1), success ζ 0 r b
  let U := WindowSplice.upper ζ 0 t (n-t) (a n)
  let E := WideCompactOrigin.event ζ ε 0 n (a n) K
  have rt : r≤t := le_min rn.le (by omega)
  have tn : t≤n := min_le_left _ _
  have td : t≤r+3 := min_le_right _ _
  have far := (min_sep (admissible n) r).trans_le lo
  have non : 0≤d n := mul_nonneg (by positivity) (ReflectedLevels.err_nonneg (admissible n))
  have joint : μ.real (E x ∩ E y) ≤ exp (3*d n)*U*Z^2 := by
    by_cases top : n≤r+3
    · have e : t=n := min_eq_left top
      have one : U=1 := by simp [U,e,WindowSplice.upper]
      rw [one,mul_one]
      have raw := WideInnerJoint.upper (ε:=ε) hp 0 r n (a n) K rn root x y (by simpa using far)
      exact raw.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (sq_nonneg _))
    · have e : t=r+3 := min_eq_right (by omega)
      have nEq : t+(n-t)=n := Nat.add_sub_of_le tn
      have buf : LadderRoutes.start (base n) (r+1)+1+length (x-y)<LadderRoutes.start (base n) (r+3)-1 := by linarith [triple (admissible n) r]
      have raw := WideIntermediateJoint.upper (ε:=ε) hp 0 r t (n-t) (a n) K (by rwa [nEq]) (by rwa [nEq]) x y
        (by simpa only [nEq,Nat.zero_add] using far) (by rw [nEq]; simpa only [Nat.zero_add,e] using buf)
      simpa only [nEq] using raw
  let C := ((band ζ (r+1)).card:ℝ)
  have row' := row r (by omega) t rt n tn (a n) root
  have card : C≤3*((n+4:ℕ):ℝ) := by
    have card := (WindowLaw.card_bounds hp (by omega : 1≤r+1)).2
    dsimp [C]
    exact_mod_cast (show (band ζ (r+1)).card ≤ 3*(n+4) by omega)
  have sq := pow_le_pow_left₀ (by dsimp [C]; positivity) card 2
  have ex := BandGeometry.exponent hp ep et eh r t n (by omega) rt tn td
  have m := mul_le_mul sq ex (exp_pos _).le (sq_nonneg _)
  calc
    _ ≤ exp (3*d n)*(U*Z^2) := by simpa only [mul_assoc] using joint
    _ ≤ exp (3*d n)*(C^2*exp (2*η*L r+(ζ+η)*(F t-F r+(F n-F r)))*H^2) :=
      mul_le_mul_of_nonneg_left row' (exp_pos _).le
    _ ≤ 2*((3*((n+4:ℕ):ℝ))^2*(((n+4:ℕ):ℝ)^20*((n.factorial:ℝ)/r.factorial)^6)*H^2) :=
      mul_le_mul er.le (mul_le_mul_of_nonneg_right m (sq_nonneg H)) (by positivity) (by norm_num)
    _ = _ := by ring

end
end WideBandPair

namespace ForestWeight
open Set MeasureTheory Real PlanarExcursion RadialMarks FactorialLadder LadderRoutes
open ForestWords RadialForests ForestConcatenation ManyExcursions ReflectedWords ReflectedLevels
open StationJobs ForestStation WindowProfiles
open scoped ENNReal
noncomputable section

private lemma prod_append (v : ℕ → Bool → ℝ) (j : ℕ) (bs cs : List Bool) :
    product v j (bs++cs)=product v j bs*product v (finish j bs) cs := by
  induction bs generalizing j with
  | nil => simp [product,finish]
  | cons b bs ih => simp only [List.cons_append,product,finish,ih,mul_assoc]

theorem exact_weight {B : ℝ} (hB : 4≤B) (j : ℕ) (cs : List ℕ) (x : Site) (f : List (Tree cs)) :
    let s := cap j cs
    StationJobs.weight (f.map (job hB j cs x)) =
      ENNReal.ofReal (1+err B)^(bits cs f).length * ENNReal.ofReal (product (idealW hB s) s (bits cs f)) := by
  induction f with
  | nil => simp [StationJobs.weight,bits,product]
  | cons t ts ih =>
    let s := cap j cs
    let v := idealW hB s
    let R := ENNReal.ofReal (1+err B)
    have c : finish s (code cs t)=s := by
      change finish (move s true) (body cs t)=s
      rw [show move s true=j+cs.length by simp [s,cap,move]]
      exact (BoundedBody.tree j cs t).2
    have prob : product v s (code cs t) = product v (j+cs.length) (body cs t) := by
      change v s true*product v (move s true) (body cs t)=_
      rw [show v s true=1 by simp [v,idealW],one_mul,show move s true=j+cs.length by simp [s,cap,move]]
    change (job hB j cs x t).weight * StationJobs.weight (ts.map (job hB j cs x)) =
      R^(code cs t++bits cs ts).length*ENNReal.ofReal (product v s (code cs t++bits cs ts))
    rw [ih,List.length_append,pow_add,prod_append,c,prob,ENNReal.ofReal_mul' (product_nonneg _ (ideal_nonneg hB _) _ _)]
    change (R^(code cs t).length*ENNReal.ofReal (product v (j+cs.length) (body cs t)))*_ = _
    dsimp only [R,v,s]; ac_rfl

def W {B : ℝ} (hB : 4≤B) (j : ℕ) (cs : List ℕ) (f : List (Tree cs)) (d : ℝ) :=
  exp d * product (idealW hB (cap j cs)) (cap j cs) (bits cs f)

lemma nonneg {B : ℝ} (hB : 4≤B) (j : ℕ) (cs : List ℕ) (f : List (Tree cs)) (d : ℝ) : 0≤W hB j cs f d :=
  mul_nonneg (exp_pos _).le (product_nonneg _ (ideal_nonneg hB _) _ _)

theorem weight_le {B : ℝ} (hB : 4≤B) (j : ℕ) (cs : List ℕ) (f : List (Tree cs)) (x : Site) (d : ℝ)
    (dd : ((bits cs f).length:ℝ)*err B≤d) :
    StationJobs.weight (f.map (job hB j cs x)) ≤ ENNReal.ofReal (W hB j cs f d) := by
  rw [exact_weight,W,ENNReal.ofReal_mul (exp_pos _).le]
  apply mul_le_mul_of_nonneg_right _ bot_le
  have er := err_nonneg hB
  have upper : (1+err B)^(bits cs f).length ≤ exp d := by
    apply le_trans _ (exp_le_exp.mpr dd)
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (err B)]) _
  rw [←ENNReal.ofReal_pow (by linarith : 0≤1+err B)]
  exact ENNReal.ofReal_le_ofReal upper

lemma sum {B : ℝ} (hB : 4≤B) (ζ : ℝ) (j n m : ℕ) (d : ℝ) :
    (∑ cs ∈ families ζ n, ∑ f ∈ forests cs m, W hB j cs f d)=exp d*success ζ j n m := by
  rw [←sum_law,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro cs hc
  let s := cap j cs
  let v := idealW hB s
  have each (f) (hf : f ∈ forests cs m) : W hB j cs f d=exp d*ForestMass.predicted (fun i => v (j+i) false) (fun i => v (j+i) true) cs m := by
    unfold W; rw [(forest_eval hB j cs m f hf).mass]
  rw [Finset.sum_congr rfl each,←BranchLaw.probability_eq hB]
  simp [probability,v,s,forest_count,mul_comm,mul_left_comm,mul_assoc]

end
end ForestWeight

namespace WideFarSitePair
open Filter Set MeasureTheory Real PlanarExcursion RadialMarks LadderRoutes ReflectedLevels
open RadialForests ForestConcatenation ManyExcursions StationJobs FirstStation ForestStation
open WindowLaw WindowProfiles SuccessfulWalk RadiusCalibration OuterCollar
open PointHitting (length length_sub_le)
open scoped ENNReal Topology
noncomputable section

def single (j n : ℕ) (x : Site) (cs : List ℕ) (f : List (Tree cs)) := run (station (start (base n) (j+cs.length)) x) (f.map (job (admissible n) j cs x)) 0

def allSites (ζ : ℝ) (j n m : ℕ) (x : Site) := ⋃ cs ∈ families ζ n, ⋃ f ∈ forests cs m, single j n x cs f

lemma included (ζ ε : ℝ) (j n m K : ℕ) (x : Site) : WideCompactOrigin.event ζ ε j n m K x ⊆ allSites ζ j n m x := by
  intro w hw
  obtain ⟨i,enter,rest⟩ := Set.mem_iUnion.mp hw
  obtain ⟨⟨_,pre⟩,endAt,_⟩ := InwardReturn.label_iff.mp enter
  obtain ⟨cs,h⟩ := Set.mem_iUnion.mp rest.1
  obtain ⟨fc,h⟩ := Set.mem_iUnion.mp h
  obtain ⟨bs,h⟩ := Set.mem_iUnion.mp h
  obtain ⟨word,walk⟩ := Set.mem_iUnion.mp h
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp word
  refine Set.mem_iUnion₂.mpr ⟨cs,fc,Set.mem_iUnion₂.mpr ⟨f,hf,?_⟩⟩
  let s := start (base n) (j+cs.length)
  apply ForestStation.prepend (station s x) _ 0 w i.1
  · intro t ht
    have v := pre t ht
    have g := (WideLocalTrips.first j n).innerGap
    change smallR j n+1<outer j n at g
    have sh : s=smallR j n := by change start (base n) (j+cs.length)=_; rw [(shape fc).1]; rfl
    change ¬ length (S 0 t w-x)≤ s
    have tr := ForestStation.shift 0 x t w
    simp only [zero_sub] at tr
    rw [←tr,sh]; linarith
  · apply ForestStation.runs
    have tr := ForestStation.shift 0 x i.1 w
    simp only [zero_sub] at tr; rw [←tr,endAt]; exact walk

private lemma dist (x y z : Site) : length (x-y) ≤ length (z-x)+length (z-y) := by
  have d := length_sub_le (z-y) (z-x)
  rw [show (z-y)-(z-x)=x-y by abel,add_comm] at d
  exact d

private lemma separated (j n : ℕ) (x y : Site) (far : 2*(outer j n+1) < length (x-y))
    (cs ds : List ℕ) (hc : cs.length=n) (hd : ds.length=n) (f : List (Tree cs)) (g : List (Tree ds)) (d : ℝ)
    (fc : ((bits cs f).length:ℝ)*err (base n)≤d) (gc : ((bits ds g).length:ℝ)*err (base n)≤d) :
    μ.real (single j n x cs f ∩ single j n y ds g) ≤ ForestWeight.W (admissible n) j cs f d * ForestWeight.W (admissible n) j ds g d := by
  let R := outer j n
  let S := smallR j n
  let B := base n
  have sx : start B (j+cs.length)=S := by rw [hc]; rfl
  have sy : start B (j+ds.length)=S := by rw [hd]; rfl
  have rx : start B (cap j cs)=R := by unfold cap; rw [hc]; rfl
  have ry : start B (cap j ds)=R := by unfold cap; rw [hd]; rfl
  have gap : S+1<R := (WideLocalTrips.first j n).innerGap
  have xside (z : Site) (h : length (z-x) ≤ R+1) : ¬ length (z-y) ≤ S := by
    intro low; change 2*(R+1)<_ at far; linarith [dist x y z]
  have yside (z : Site) (h : length (z-y) ≤ R+1) : ¬ length (z-x) ≤ S := by
    intro low; change 2*(R+1)<_ at far; linarith [dist x y z]
  have pair := TwoStations.product_bound (station (start B (j+cs.length)) x) (station (start B (j+ds.length)) y)
    (f.map (job (admissible n) j cs x)) (g.map (job (admissible n) j ds y))
    (by intro h hh; obtain ⟨t,_,rfl⟩ := List.mem_map.mp hh
        apply quiet_job; intro z le; change ¬ length (z-y) ≤ start B (j+ds.length); rw [sy]; exact xside z (rx ▸ le))
    (by intro h hh; obtain ⟨t,_,rfl⟩ := List.mem_map.mp hh
        apply quiet_job; intro z le; change ¬ length (z-x) ≤ start B (j+cs.length); rw [sx]; exact yside z (ry ▸ le))
    (by intro z h; change length (z-x) ≤ start B (j+cs.length) at h; rw [sx] at h
        change ¬ length (z-y) ≤ start B (j+ds.length); rw [sy]; exact xside z (by linarith)) 0
  have hi := pair.trans (mul_le_mul' (ForestWeight.weight_le (admissible n) j cs f x d fc) (ForestWeight.weight_le (admissible n) j ds g y d gc))
  simpa only [single,B,measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal (ForestWeight.nonneg _ _ _ _ _)] using ENNReal.toReal_mono (by finiteness) hi

private lemma union_bound {ι : Type*} (s : Finset ι) (A : ι → Set Path) (C : Set Path) :
    μ.real ((⋃ i∈s, A i) ∩ C) ≤ ∑ i ∈ s, μ.real (A i ∩ C) := by
  apply le_trans _ (measureReal_biUnion_finset_le (μ:=μ) s (fun i => A i ∩ C))
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro w ⟨v,h⟩; obtain ⟨i,m,hit⟩ := Set.mem_iUnion₂.mp v
  exact Set.mem_iUnion₂.mpr ⟨i,m,hit,h⟩

private lemma sum_side (ζ : ℝ) (j n m : ℕ) (x : Site) (d L : ℝ) (C : Set Path)
    (one : ∀ cs ∈ families ζ n, ∀ f ∈ forests cs m, μ.real (single j n x cs f ∩ C) ≤ ForestWeight.W (admissible n) j cs f d*L) :
    μ.real (allSites ζ j n m x ∩ C) ≤ (exp d*success ζ j n m)*L := by
  rw [←ForestWeight.sum (admissible n),Finset.sum_mul]
  apply (union_bound (families ζ n) (fun cs => ⋃ f∈forests cs m, single j n x cs f) C).trans
  apply Finset.sum_le_sum; intro cs hc
  rw [Finset.sum_mul]
  exact (union_bound (forests cs m) _ C).trans (Finset.sum_le_sum (one cs hc))

theorem upper (ζ ε : ℝ) (j n m K : ℕ) (x y : Site) (far : 2*(outer j n+1) < length (x-y)) :
    let d := ((2*(m+budget ζ n):ℕ):ℝ)*err (base n)
    μ.real (WideCompactOrigin.event ζ ε j n m K x ∩ WideCompactOrigin.event ζ ε j n m K y) ≤ (exp d*success ζ j n m)^2 := by
  let d := ((2*(m+budget ζ n):ℕ):ℝ)*err (base n)
  let H := exp d*success ζ j n m
  have budget' (cs) (hc : cs∈families ζ n) (f) (hf : f∈forests cs m) : ((bits cs f).length:ℝ)*err (base n)≤d := by
    rw [bits_length cs m f hf]
    apply mul_le_mul_of_nonneg_right _ (err_nonneg (admissible n))
    exact_mod_cast (show 2*(m+cs.sum)≤2*(m+budget ζ n) by linarith [(shape hc).2])
  have inc := measureReal_mono (μ:=μ) (Set.inter_subset_inter (included ζ ε j n m K x) (included ζ ε j n m K y))
  apply inc.trans
  rw [pow_two]
  apply sum_side
  intro cs hc f hf
  rw [inter_comm,mul_comm]
  apply sum_side
  intro ds hd g hg
  rw [inter_comm,mul_comm]
  exact separated j n x y far cs ds (shape hc).1 (shape hd).1 f g d (budget' cs hc f hf) (budget' ds hd g hg)

end
end WideFarSitePair

namespace WideFarLimit
open Filter Set MeasureTheory Real PlanarExcursion WindowLaw WindowProfiles
open SuccessfulWalk RadiusCalibration ReflectedLevels
open PointHitting (length)
open scoped Topology
noncomputable section

theorem product {ζ ε η : ℝ} (hp : 0<ζ) (ep : 0<ε) (he : 0<η) (j K : ℕ) (a : ℕ → ℕ)
    (hw : ∀ᶠ n in atTop, near ζ (n+1) (a n)) :
    ∀ᶠ n in atTop, ∀ x y, WideCompactOrigin.target j n x → WideCompactOrigin.target j n y →
      2*(outer j n+1) < length (x-y) →
      let E := WideCompactOrigin.event ζ ε j n (a n) K
      μ.real (E x ∩ E y) ≤ (1+η)*μ.real (E x)*μ.real (E y) := by
  let F := fun t : ℝ => (1+η)*(1-t)^2
  have ft : Tendsto F (𝓝 0) (𝓝 (1+η)) := by
    have raw : Continuous F := by dsimp [F]; fun_prop
    simpa [F] using (raw.continuousAt (x:=0)).tendsto
  have ok : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), 1<F t ∧ t<1 := (ft.eventually (lt_mem_nhds (by linarith))).and (gt_mem_nhds (by norm_num))
  obtain ⟨s,sp,fs,sl⟩ : ∃ s : ℝ, 0<s ∧ 1<F s ∧ s<1 := by
    obtain ⟨r,rp,h⟩ := Metric.mem_nhds_iff.mp ok
    refine ⟨r/2,by linarith,h ?_⟩
    simp only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by linarith : 0<r/2)]; linarith
  let d (n : ℕ) := ((2*(a n+budget ζ n):ℕ):ℝ)*err (base n)
  have dt : Tendsto d atTop (𝓝 0) := SuccessfulWalk.small hp a hw
  have et : Tendsto (fun n => (exp (d n))^2) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_exp.continuousAt.tendsto.comp dt).pow 2
  have pp := (tendsto_add_atTop_nat 1).eventually (WindowSum.parent_pos hp)
  filter_upwards [WideCompactOrigin.mass hp ep sp j K a hw,et.eventually (gt_mem_nhds fs),hw,pp] with n bound small w pp x y hx hy sep
  let H := success ζ j n (a n)
  let E := WideCompactOrigin.event ζ ε j n (a n) K
  have positive : 0<H := SuccessfulChain.pos hp _ _ _ (pp _ w)
  have lower (z : Site) (hz : WideCompactOrigin.target j n z) : (1-s)*H ≤ μ.real (E z) := by
    obtain ⟨a,_⟩ := abs_lt.mp (bound z hz)
    change -s < μ.real (E z)/H-1 at a
    exact (le_div_iff₀ positive).mp (by linarith)
  have non : 0≤(1-s)*H := mul_nonneg (by linarith) positive.le
  have both := mul_le_mul (lower x hx) (lower y hy) non measureReal_nonneg
  have cmp := mul_le_mul_of_nonneg_right small.le (sq_nonneg H)
  calc
    _ ≤ (exp (d n)*H)^2 := WideFarSitePair.upper ζ ε j n (a n) K x y sep
    _ ≤ F s*H^2 := by simpa only [mul_pow] using cmp
    _ = (1+η)*(((1-s)*H)*((1-s)*H)) := by unfold F; ring
    _ ≤ (1+η)*(μ.real (E x)*μ.real (E y)) := mul_le_mul_of_nonneg_left both (by linarith)
    _ = _ := by ring

end
end WideFarLimit

namespace VacantSecond
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (s : Finset ι) (A : ι → Set Ω)

def count (w : Ω) : ℝ := ∑ i ∈ s, (A i).indicator (1 : Ω → ℝ) w
def anyEvent := ⋃ i ∈ s, A i
def sumOne := ∑ i ∈ s, μ.real (A i)
def sumTwo := ∑ i ∈ s, ∑ j ∈ s, μ.real (A i ∩ A j)

variable (hm : ∀ i ∈ s, MeasurableSet (A i))
include hm

private lemma int_one : ∫ w, count s A w ∂μ = sumOne (μ:=μ) s A := by
  have hi (i) (h : i ∈ s) : Integrable ((A i).indicator (1 : Ω → ℝ)) μ := (integrable_const _).indicator (hm i h)
  unfold count sumOne
  rw [integral_finsetSum _ hi]
  apply Finset.sum_congr rfl
  exact fun i h => integral_indicator_one (hm i h)

lemma second_eq : ∫ w, (count s A w)^2 ∂μ = sumTwo (μ:=μ) s A := by
  classical
  let F := fun i j => (A i ∩ A j).indicator (1 : Ω → ℝ)
  have eq (w : Ω) : (count s A w)^2 = ∑ i ∈ s, ∑ j ∈ s, F i j w := by
    simp only [count,pow_two,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hi : w ∈ A i <;> by_cases hj : w ∈ A j <;> simp [F,hi,hj]
  have hi (i) (a : i ∈ s) (j) (b : j ∈ s) : Integrable (F i j) μ :=
    (integrable_const _).indicator ((hm i a).inter (hm j b))
  simp_rw [eq]
  rw [integral_finsetSum _ (fun i a => integrable_finsetSum _ (hi i a))]
  apply Finset.sum_congr rfl
  intro i a
  rw [integral_finsetSum _ (hi i a)]
  apply Finset.sum_congr rfl
  intro j b
  exact integral_indicator_one ((hm i a).inter (hm j b))

/-- Finite second-moment inequality with intersections, valid for arbitrary
dependence among the events. -/
theorem union_lower :
    (sumOne (μ:=μ) s A)^2 ≤ μ.real (anyEvent s A) * sumTwo (μ:=μ) s A := by
  classical
  have hu : MeasurableSet (anyEvent s A) := Finset.measurableSet_biUnion s hm
  let g := (anyEvent s A).indicator (1 : Ω → ℝ)
  have gnn (w : Ω) : 0 ≤ g w := by by_cases h : w ∈ anyEvent s A <;> simp [g,h]
  have nn (w : Ω) : 0 ≤ count s A w := by
    apply Finset.sum_nonneg
    intro i _
    by_cases h : w ∈ A i <;> simp [h]
  have fg (w : Ω) : count s A w * g w = count s A w := by
    by_cases h : w ∈ anyEvent s A
    · simp [g,h]
    · have none (i : ι) (hi : i ∈ s) : w ∉ A i := fun hw => h (Set.mem_iUnion₂.mpr ⟨i,hi,hw⟩)
      have zero : count s A w = 0 := Finset.sum_eq_zero fun i hi => by simp [none i hi]
      simp [zero]
  have gs (w : Ω) : (g w)^2 = g w := by by_cases h : w ∈ anyEvent s A <;> simp [g,h]
  have hp (i) (hi : i ∈ s) : MemLp ((A i).indicator (1 : Ω → ℝ)) (ENNReal.ofReal 2) μ :=
    (memLp_const (1:ℝ)).indicator (hm i hi)
  have hc : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (ae_of_all μ nn) (ae_of_all μ gnn) (memLp_finsetSum _ hp)
    (show MemLp g (ENNReal.ofReal 2) μ from (memLp_const (1:ℝ)).indicator hu)
  change (∫ w, count s A w * g w ∂μ) ≤ (∫ w, (count s A w)^(2:ℝ) ∂μ)^(1/(2:ℝ)) *
    (∫ w, (g w)^(2:ℝ) ∂μ)^(1/(2:ℝ)) at h
  simp_rw [fg,Real.rpow_two,gs] at h
  rw [int_one s A hm,second_eq s A hm,show ∫ w, g w ∂μ = μ.real (anyEvent s A) from integral_indicator_one hu,
    ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at h
  have p : 0 ≤ sumOne (μ:=μ) s A := Finset.sum_nonneg (fun _ _ => measureReal_nonneg)
  have pp : 0 ≤ sumTwo (μ:=μ) s A := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => measureReal_nonneg))
  have hsq := pow_le_pow_left₀ p h 2
  rw [mul_pow,Real.sq_sqrt pp,Real.sq_sqrt measureReal_nonneg,mul_comm] at hsq
  exact hsq

end
end VacantSecond

namespace WideScreenMean
open Filter Set MeasureTheory Real PlanarExcursion WideCompactOrigin WindowLaw WindowProfiles
open WideLocalClockScale WideSmallClockQuota SuccessfulChain
open scoped Topology
noncomputable section

def mean (ζ ε : ℝ) (j n m K : ℕ) := VacantSecond.sumOne (μ:=μ) (WideScreenGrid.box (size j n)) (event ζ ε j n m K)

theorem lower {ζ ε : ℝ} (hp : 0<ζ) (ep : 0<ε) (j K : ℕ) (a : ℕ → ℕ)
    (hw : ∀ᶠ n in atTop, near ζ (n+1) (a n)) :
    ∀ᶠ n in atTop, (disc j n)^2*success ζ j n (a n)/512 ≤ mean ζ ε j n (a n) K := by
  classical
  have pp := (tendsto_add_atTop_nat 1).eventually (WindowSum.parent_pos hp)
  filter_upwards [WideCompactOrigin.mass hp ep (show 0<(1/2:ℝ) by norm_num) j K a hw,hw,pp,eventually_ge_atTop 16] with n prob w pp hn
  let H := success ζ j n (a n)
  let s := WideScreenGrid.box (size j n)
  have pos : 0<H := SuccessfulChain.pos hp _ _ _ (pp _ w)
  have pop := WideScreenGrid.population (le_trans (by omega : 16≤n+2) (WideScreenGrid.size_ge j n))
  rw [cast_size] at pop
  have lower (x : Site) (hx : x∈s) : H/2 ≤ μ.real (event ζ ε j n (a n) K x) := by
    have h := (abs_lt.mp (prob x (WideScreenGrid.targets hn hx))).1
    change -(1/2:ℝ) < μ.real (event ζ ε j n (a n) K x)/H-1 at h
    have := (le_div_iff₀ pos).mp (show 1/2 ≤ μ.real (event ζ ε j n (a n) K x)/H by linarith)
    linarith
  calc
    _ = ((disc j n)^2/256)*(H/2) := by ring
    _ ≤ (s.card:ℝ)*(H/2) := mul_le_mul_of_nonneg_right pop (by positivity)
    _ = ∑ _x ∈ s, H/2 := by simp
    _ ≤ _ := Finset.sum_le_sum lower

lemma disk_log (j : ℕ) : Tendsto (fun n => log (disc j n)/F n) atTop (𝓝 3) := by
  have r := (logscale j).div RadiusCalibration.factorial_scale (one_ne_zero' ℝ)
  apply Tendsto.congr' _ (by simpa using r)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have p : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have pp : BranchScaling.deltaScale n ≠ 0 := by unfold BranchScaling.deltaScale BranchScaling.L; positivity [log_pos p,show 0<(n:ℝ) by linarith]
  change (log (disc j n)/BranchScaling.deltaScale n)/(F n/BranchScaling.deltaScale n)=_
  rw [div_div_div_cancel_right₀ pp]

theorem diverges {ζ ε : ℝ} (hp : 0<ζ) (hz : ζ<6) (ep : 0<ε) (j K : ℕ) (a : ℕ → ℕ)
    (hw : ∀ᶠ n in atTop, near ζ (n+1) (a n)) :
    Tendsto (fun n => mean ζ ε j n (a n) K) atTop atTop := by
  let f (n : ℕ) := 2*log (disc j n)+log (success ζ j n (a n))
  have t : Tendsto (fun n => f n/F n) atTop (𝓝 (6-ζ)) := by
    have h := ((tendsto_const_nhds (x:=(2:ℝ))).mul (disk_log j)).add (SuccessfulChain.exponent hp j a hw)
    apply Tendsto.congr' _ (by convert h using 2 <;> ring)
    filter_upwards with n
    change 2*(log (disc j n)/F n)+log (success ζ j n (a n))/F n=_
    unfold f; ring
  have ft : Tendsto f atTop atTop := by
    have h := (F_top.atTop_mul_pos (by linarith : 0<6-ζ) t)
    apply Tendsto.congr' _ h
    filter_upwards [F_top.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  have pp := (tendsto_add_atTop_nat 1).eventually (WindowSum.parent_pos hp)
  apply tendsto_atTop_mono' _ _ ((tendsto_exp_atTop.comp ft).atTop_div_const (by norm_num : (0:ℝ)<512))
  filter_upwards [lower hp ep j K a hw,hw,pp] with n low w pp
  have pos := SuccessfulChain.pos hp j n (a n) (pp _ w)
  change exp (2*log (disc j n)+log (success ζ j n (a n)))/512 ≤ _
  rw [exp_add,exp_log pos,show exp (2*log (disc j n))=(disc j n)^2 by simpa [exp_log (disc_pos j n)] using exp_nat_mul (log (disc j n)) 2]
  exact low

end
end WideScreenMean

namespace WideScreenSecond
open Filter Set MeasureTheory Real PlanarExcursion WideCompactOrigin WindowLaw RadiusCalibration
open PointHitting (length)
open scoped Topology
noncomputable section

def nearSum (ζ ε : ℝ) (j n m K : ℕ) :=
  let s := WideScreenGrid.box (WideSmallClockQuota.size j n)
  let E := event ζ ε j n m K
  ∑ x ∈ s, ∑ y ∈ s, if length (x-y)≤2*(outer j n+1) then μ.real (E x ∩ E y) else 0

def anySite (ζ ε : ℝ) (j n m K : ℕ) := VacantSecond.anyEvent (WideScreenGrid.box (WideSmallClockQuota.size j n)) (event ζ ε j n m K)

theorem second {ζ ε η : ℝ} (hp : 0<ζ) (ep : 0<ε) (he : 0<η) (j K : ℕ) (a : ℕ → ℕ)
    (hw : ∀ᶠ n in atTop, near ζ (n+1) (a n)) :
    ∀ᶠ n in atTop, let s := WideScreenGrid.box (WideSmallClockQuota.size j n)
      let E := event ζ ε j n (a n) K
      VacantSecond.sumTwo (μ:=μ) s E ≤ nearSum ζ ε j n (a n) K + (1+η)*(WideScreenMean.mean ζ ε j n (a n) K)^2 := by
  classical
  filter_upwards [WideFarLimit.product hp ep he j K a hw,eventually_ge_atTop 16] with n bound hn
  let s := WideScreenGrid.box (WideSmallClockQuota.size j n)
  let E := event ζ ε j n (a n) K
  let close (x y : Site) := if length (x-y)≤2*(outer j n+1) then μ.real (E x ∩ E y) else 0
  have term (x : Site) (hx : x∈s) (y : Site) (hy : y∈s) :
      μ.real (E x ∩ E y) ≤ close x y + ((1+η)*μ.real (E x))*μ.real (E y) := by
    dsimp only [close]
    split_ifs with h
    · linarith [mul_nonneg (mul_nonneg (by linarith : 0≤1+η) (measureReal_nonneg (μ:=μ) (s:=E x))) (measureReal_nonneg (μ:=μ) (s:=E y))]
    · simpa using bound x y (WideScreenGrid.targets hn hx) (WideScreenGrid.targets hn hy) (lt_of_not_ge h)
  change (∑ x ∈ s, ∑ y ∈ s, μ.real (E x ∩ E y)) ≤ _
  calc
    _ ≤ ∑ x ∈ s, ∑ y ∈ s, (close x y + ((1+η)*μ.real (E x))*μ.real (E y)) :=
      Finset.sum_le_sum fun x hx => Finset.sum_le_sum (term x hx)
    _ = _ := by
      change _ = (∑ x ∈ s, ∑ y ∈ s, close x y)+(1+η)*(∑ x ∈ s, μ.real (E x))^2
      simp only [Finset.sum_add_distrib,pow_two,← Finset.mul_sum,← Finset.sum_mul,mul_assoc]

theorem enough {ζ ε : ℝ} (hp : 0<ζ) (hz : ζ<6) (ep : 0<ε) (j K : ℕ) (a : ℕ → ℕ)
    (hw : ∀ᶠ n in atTop, near ζ (n+1) (a n))
    (hclose : Tendsto (fun n => nearSum ζ ε j n (a n) K/(WideScreenMean.mean ζ ε j n (a n) K)^2) atTop (𝓝 0)) :
    Tendsto (fun n => μ.real (anySite ζ ε j n (a n) K)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  let η := δ/4
  have he : 0<η := by dsimp [η]; positivity
  filter_upwards [second hp ep he j K a hw,hclose.eventually (gt_mem_nhds he),
    (WideScreenMean.diverges hp hz ep j K a hw).eventually_gt_atTop 0] with n h2 hc hm
  let M := WideScreenMean.mean ζ ε j n (a n) K
  let U := μ.real (anySite ζ ε j n (a n) K)
  let s := WideScreenGrid.box (WideSmallClockQuota.size j n)
  let E := event ζ ε j n (a n) K
  have hp2 : 0<M^2 := sq_pos_of_pos hm
  have h := VacantSecond.union_lower (μ:=μ) s E (fun x _ => WideCompactOrigin.measurable _ _ _ _ _ _ _)
  have nn : 0≤U := measureReal_nonneg
  have one : U≤1 := measureReal_le_one
  have hc' := (div_lt_iff₀ hp2).mp hc
  have h2' : VacantSecond.sumTwo (μ:=μ) s E ≤ (1+2*η)*M^2 := by
    change _ ≤ nearSum ζ ε j n (a n) K + (1+η)*M^2 at h2
    linarith
  have i : M^2 ≤ U*((1+2*η)*M^2) := h.trans (mul_le_mul_of_nonneg_left h2' nn)
  rw [← mul_assoc] at i
  have i' : 1 ≤ U*(1+2*η) := le_of_mul_le_mul_right (by simpa using i : 1*M^2 ≤ U*(1+2*η)*M^2) hp2
  change dist U 1 < δ
  rw [Real.dist_eq,abs_of_nonpos (by linarith : U-1≤0)]
  dsimp [η] at i'
  nlinarith [mul_nonneg (sub_nonneg.mpr one) hd.le]

end
end WideScreenSecond

namespace WideScreenCover
open Filter Set MeasureTheory Real PlanarExcursion WideCompactOrigin WindowLaw WideSmallClockQuota
open WideScreenSecond
open scoped Topology
noncomputable section

theorem early_le {ζ c ε : ℝ} (hp : 0<ζ) (hc : 0<c) (j K : ℕ) (kp : 0<K) (gap : 9*c < fraction K ε*ζ)
    (a : ℕ → ℕ) (hw : ∀ᶠ n in atTop, near ζ (n+1) (a n)) :
    ∀ᶠ n in atTop, μ.real (ExcursionCover.early c (size j n)) ≤ 1-μ.real (anySite ζ ε j n (a n) K) := by
  filter_upwards [WideCompactOrigin.subset hp hc j K kp gap a hw,eventually_ge_atTop 16] with n bound hn
  let M := size j n
  let A := anySite ζ ε j n (a n) K
  have meas : MeasurableSet A := Finset.measurableSet_biUnion _ (fun x _ => WideCompactOrigin.measurable _ _ _ _ _ _ _)
  have sub : ExcursionCover.early c M ⊆ Aᶜ := by
    rintro w ⟨u,covered,early⟩ inside
    obtain ⟨x,hx,witness⟩ := Set.mem_iUnion₂.mp inside
    obtain ⟨t,ends,avoids⟩ := bound x (WideScreenGrid.targets hn hx) witness
    have xmem := (WideScreenGrid.inside (le_trans (by omega : 16≤n+2) (WideScreenGrid.size_ge j n)) hx).1
    obtain ⟨i,hi,visit⟩ := covered x xmem
    by_cases ht : t≤u
    · exact early ⟨t,ht,ends⟩
    · apply avoids i (by omega)
      simpa [S] using visit
  exact (measureReal_mono (μ:=μ) sub).trans_eq (by rw [measureReal_compl meas,probReal_univ])

end
end WideScreenCover

namespace NearSites
open PlanarExcursion PointHitting
noncomputable section

def near (points : Finset PlanarExcursion.Site) (x : PlanarExcursion.Site) (r : ℝ) :
    Finset PlanarExcursion.Site := by
  classical
  exact points.filter (fun y => length (x-y) < r)

theorem bound (points : Finset PlanarExcursion.Site) (x : PlanarExcursion.Site) {r : ℝ}
    (hr : 1 ≤ r) : ((near points x r).card : ℝ) ≤ 25*r^2 := by
  classical
  let R : ℤ := ⌊r⌋₊+1
  let box := (Finset.Icc (x.1-R) (x.1+R)) ×ˢ (Finset.Icc (x.2-R) (x.2+R))
  have rp : 0 ≤ R := by unfold R; positivity
  have big : r ≤ (R:ℝ) := by simpa [R] using (Nat.lt_floor_add_one r).le
  have small : (R:ℝ) ≤ r+1 := by
    simp only [R,Int.cast_add,Int.cast_natCast,Int.cast_one]
    linarith [Nat.floor_le (show 0 ≤ r by linarith)]
  have sub : near points x r ⊆ box := by
    intro y hy
    have hy' : length (x-y) < r := (Finset.mem_filter.mp hy).2
    have en := (sq_le_sq₀ (length_nonneg _) (show 0 ≤ (R:ℝ) by exact_mod_cast rp)).mpr (hy'.le.trans big)
    rw [length_sq] at en
    have hh : (x.1-y.1)^2+(x.2-y.2)^2 ≤ R^2 := by
      change ((↑(x.1-y.1):ℝ))^2+((↑(x.2-y.2):ℝ))^2 ≤ (R:ℝ)^2 at en
      exact_mod_cast en
    have h1 := (sq_le_sq₀ (abs_nonneg (x.1-y.1)) rp).mp
      (by rw [sq_abs]; linarith [sq_nonneg (x.2-y.2)])
    have h2 := (sq_le_sq₀ (abs_nonneg (x.2-y.2)) rp).mp
      (by rw [sq_abs]; linarith [sq_nonneg (x.1-y.1)])
    obtain ⟨l1,u1⟩ := abs_le.mp h1
    obtain ⟨l2,u2⟩ := abs_le.mp h2
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have cardinal : (box.card:ℝ) = (2*(R:ℝ)+1)^2 := by
    simp only [box,Finset.card_product,Int.card_Icc,Nat.cast_mul]
    have card (u : ℤ) : (u+R+1-(u-R)).toNat = (2*R+1).toNat := by congr 1; ring
    rw [card,card,← pow_two]
    congr 1
    norm_cast
  have hsq := pow_le_pow_left₀ (show 0 ≤ 2*(R:ℝ)+1 by positivity)
    (show 2*(R:ℝ)+1 ≤ 5*r by linarith) 2
  have hcard : ((near points x r).card:ℝ) ≤ box.card := by exact_mod_cast Finset.card_le_card sub
  rw [cardinal] at hcard
  nlinarith

end
end NearSites

namespace WideScreenSmallPairs
open Filter Set MeasureTheory Real PlanarExcursion WideCompactOrigin WindowLaw WideSmallClockQuota
open WideScreenMean WindowProfiles SuccessfulChain WideLocalClockScale
open PointHitting (length)
open scoped Topology
noncomputable section

def short (ζ ε : ℝ) (j n m K : ℕ) (r : ℝ) :=
  let s := WideScreenGrid.box (size j n)
  let E := event ζ ε j n m K
  ∑ x ∈ s, ∑ y ∈ NearSites.near s x r, μ.real (E x ∩ E y)

theorem bound (ζ ε : ℝ) (j n m K : ℕ) {r : ℝ} (hr : 1≤r) :
    short ζ ε j n m K r ≤ 25*r^2*mean ζ ε j n m K := by
  classical
  let s := WideScreenGrid.box (size j n)
  let E := event ζ ε j n m K
  change (∑ x ∈ s, ∑ y ∈ NearSites.near s x r, μ.real (E x ∩ E y)) ≤ 25*r^2*(∑ x ∈ s, μ.real (E x))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  calc
    _ ≤ ∑ _y ∈ NearSites.near s x r, μ.real (E x) := Finset.sum_le_sum fun y _ => measureReal_mono inter_subset_left
    _ = _ := by simp
    _ ≤ 25*r^2*μ.real (E x) := mul_le_mul_of_nonneg_right (NearSites.bound s x hr) measureReal_nonneg

lemma growth {ζ ε b : ℝ} (hp : 0<ζ) (ep : 0<ε) (hb : 2*b<6-ζ) (j K : ℕ) (a : ℕ → ℕ)
    (hw : ∀ᶠ n in atTop, near ζ (n+1) (a n)) :
    Tendsto (fun n => mean ζ ε j n (a n) K/(exp (b*F n))^2) atTop atTop := by
  let f (n : ℕ) := 2*log (disc j n)+log (success ζ j n (a n))-2*b*F n
  have t : Tendsto (fun n => f n/F n) atTop (𝓝 (6-ζ-2*b)) := by
    have h := (((tendsto_const_nhds (x:=(2:ℝ))).mul (disk_log j)).add (SuccessfulChain.exponent hp j a hw)).sub (tendsto_const_nhds (x:=2*b))
    apply Tendsto.congr' _ (by convert h using 2 <;> ring)
    filter_upwards [F_top.eventually_gt_atTop 0] with n p
    change 2*(log (disc j n)/F n)+log (success ζ j n (a n))/F n-2*b=_
    unfold f; field_simp [p.ne']
  have ft : Tendsto f atTop atTop := by
    have h := F_top.atTop_mul_pos (by linarith : 0<6-ζ-2*b) t
    apply Tendsto.congr' _ h
    filter_upwards [F_top.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  have pp := (tendsto_add_atTop_nat 1).eventually (WindowSum.parent_pos hp)
  apply tendsto_atTop_mono' _ _ ((tendsto_exp_atTop.comp ft).atTop_div_const (by norm_num : (0:ℝ)<512))
  filter_upwards [WideScreenMean.lower hp ep j K a hw,hw,pp] with n low w pp
  have pos := SuccessfulChain.pos hp j n (a n) (pp _ w)
  change exp (2*log (disc j n)+log (success ζ j n (a n))-2*b*F n)/512 ≤ _
  rw [exp_sub,exp_add,exp_log pos,show exp (2*log (disc j n))=(disc j n)^2 by simpa [exp_log (disc_pos j n)] using exp_nat_mul (log (disc j n)) 2,
      show exp (2*b*F n)=exp (b*F n)^2 by rw [mul_assoc]; simpa using exp_nat_mul (b*F n) 2,div_right_comm]
  exact div_le_div_of_nonneg_right low (sq_nonneg _)

theorem negligible {ζ ε b : ℝ} (hp : 0<ζ) (ep : 0<ε) (bp : 0≤b) (hb : 2*b<6-ζ) (j K : ℕ) (a : ℕ → ℕ)
    (hw : ∀ᶠ n in atTop, near ζ (n+1) (a n)) :
    Tendsto (fun n => short ζ ε j n (a n) K (exp (b*F n))/(mean ζ ε j n (a n) K)^2) atTop (𝓝 0) := by
  have t := tendsto_inv_atTop_zero.comp (growth hp ep hb j K a hw)
  have upper := (tendsto_const_nhds (x:=(25:ℝ))).mul t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => (0:ℝ)) tendsto_const_nhds (by simpa using upper)
  · filter_upwards with n
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => measureReal_nonneg) (sq_nonneg _)
  · filter_upwards [F_top.eventually_gt_atTop 0,(WideScreenMean.diverges hp (by linarith) ep j K a hw).eventually_gt_atTop 0] with n fn hm
    have h := div_le_div_of_nonneg_right (bound ζ ε j n (a n) K (one_le_exp (mul_nonneg bp fn.le))) (sq_nonneg (mean ζ ε j n (a n) K))
    apply h.trans_eq
    field_simp [hm.ne']

end
end WideScreenSmallPairs

namespace WideScreenMiddle
open Filter Set MeasureTheory Real PlanarExcursion WideCompactOrigin WindowLaw WideSmallClockQuota
open WideScreenSecond WideScreenSmallPairs WideScreenMean SuccessfulChain
open PointHitting (length)
open scoped Topology
noncomputable section

def middle (ζ ε : ℝ) (j n m K : ℕ) (r : ℝ) :=
  let s := WideScreenGrid.box (size j n)
  let E := event ζ ε j n m K
  ∑ x ∈ s, ∑ y ∈ s, if r ≤ length (x-y) ∧ length (x-y) ≤ 2*(RadiusCalibration.outer j n+1) then μ.real (E x ∩ E y) else 0

lemma split (ζ ε : ℝ) (j n m K : ℕ) (r : ℝ) :
    nearSum ζ ε j n m K ≤ short ζ ε j n m K r + middle ζ ε j n m K r := by
  classical
  unfold nearSum short middle
  dsimp only
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  rw [NearSites.near,Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y hy
  split_ifs <;> first | linarith [measureReal_nonneg (μ:=μ) (s:=event ζ ε j n m K x ∩ event ζ ε j n m K y)] | grind

theorem reduction {c : ℝ} (hc : 0<c) (hc' : c<2/3) (j : ℕ) :
    ∃ ζ ε b : ℝ, ∃ K : ℕ, 9*c<ζ ∧ ζ<6 ∧ 0<ε ∧ 0<b ∧ 0<K ∧
      let a := fun n => mid ζ (n+1)
      (Tendsto (fun n => middle ζ ε j n (a n) K (exp (b*F n))/(mean ζ ε j n (a n) K)^2) atTop (𝓝 0) →
        Tendsto (fun n => μ.real (ExcursionCover.early c (size j n))) atTop (𝓝 0)) := by
  obtain ⟨ζ,gap,hz⟩ := exists_between (show 9*c<6 by linarith)
  have hp : 0<ζ := by linarith
  let b := (6-ζ)/4
  have bp : 0<b := by dsimp [b]; linarith
  obtain ⟨K,kp,ε,ep,hK⟩ := choose hp gap
  refine ⟨ζ,ε,b,K,gap,hz,ep,bp,kp,?_⟩
  let a := fun n : ℕ => mid ζ (n+1)
  have hw : ∀ᶠ n in atTop, near ζ (n+1) (a n) := Eventually.of_forall fun n => round_near hp (by omega)
  dsimp only
  intro hmid
  have sm := negligible hp ep bp.le (by dsimp [b]; linarith) j K a hw
  have near0 : Tendsto (fun n => nearSum ζ ε j n (a n) K/(mean ζ ε j n (a n) K)^2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => (0:ℝ)) tendsto_const_nhds (by simpa using sm.add hmid)
    · filter_upwards with n
      apply div_nonneg _ (sq_nonneg _)
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> first | exact measureReal_nonneg | rfl
    · filter_upwards with n
      simpa [add_div] using div_le_div_of_nonneg_right (split ζ ε j n (a n) K (exp (b*F n))) (sq_nonneg (mean ζ ε j n (a n) K))
  have full := WideScreenSecond.enough hp hz ep j K a hw near0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => (0:ℝ)) tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub full) (Eventually.of_forall fun _ => measureReal_nonneg)
    (WideScreenCover.early_le hp hc j K kp hK a hw)

end
end WideScreenMiddle

namespace BandArea
open Real Filter Set RadialMarks FactorialLadder LadderRoutes SuccessfulWalk RadiusCalibration BandGeometry
open BranchScaling SuccessfulChain
open scoped Topology
noncomputable section

lemma factorial4 (r n : ℕ) (rn : r≤n) : ((r+4).factorial:ℝ) ≤ (r.factorial:ℝ)*((n+4:ℕ):ℝ)^4 := by
  have step (i : ℕ) (hi : i≤4) : ((r+i).factorial:ℝ) ≤ (r.factorial:ℝ)*((n+4:ℕ):ℝ)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show r+(i+1)=(r+i)+1 by omega,Nat.factorial_succ,Nat.cast_mul,pow_succ,←mul_assoc,mul_comm ((r+i+1:ℕ):ℝ)]
      exact mul_le_mul (ih (by omega)) (by exact_mod_cast (show r+i+1≤n+4 by omega)) (by positivity) (by positivity)
  exact step 4 le_rfl

lemma radius (r n : ℕ) (rn : r≤n) :
    (bandR (base n) (r+1))^2*((n.factorial:ℝ)/r.factorial)^6 ≤
      36*((n+4:ℕ):ℝ)^24*(outer 0 n)^2 := by
  let X : ℝ := ((n+4:ℕ):ℝ)
  let R := start (base n) (r+2)
  let B := base n
  have bp : 4≤B := admissible n
  have R1 : 1≤R := by have h := base_le (by linarith : 0≤B) (r+4); change B≤R at h; linarith
  have hp : 0<(r.factorial:ℝ) := by positivity
  have div : 0≤(n.factorial:ℝ)/r.factorial := by positivity
  have f := mul_le_mul_of_nonneg_right (factorial4 r n rn) div
  have eq : (r.factorial:ℝ)*X^4*((n.factorial:ℝ)/r.factorial)=X^4*n.factorial := by field_simp
  rw [show ((r.factorial:ℝ)*((n+4:ℕ):ℝ)^4*((n.factorial:ℝ)/r.factorial))=X^4*n.factorial from eq] at f
  have ramp := (f.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_le (show n≤n+3 by omega) : (n.factorial:ℝ) ≤ (n+3).factorial) (by positivity : 0≤X^4)))
  have cube := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ramp 3) (by linarith : 0≤B)
  have room : R*((n.factorial:ℝ)/r.factorial)^3 ≤ X^12*(outer 0 n) := by
    change (B*((r+4).factorial:ℝ)^3)*_ ≤ X^12*(B*((0+n+1+2).factorial:ℝ)^3)
    rw [Nat.zero_add]
    calc
      _ = B*((((r+4).factorial:ℝ))*((n.factorial:ℝ)/r.factorial))^3 := by ring
      _ ≤ _ := cube
      _ = _ := by ring
  have small : bandR B (r+1) ≤ 6*R := by change 3*(R+1)≤_; linarith
  have lower : 0≤bandR B (r+1)*((n.factorial:ℝ)/r.factorial)^3 := mul_nonneg (by change 0≤3*(R+1); linarith) (pow_nonneg div _)
  have prod : bandR B (r+1)*((n.factorial:ℝ)/r.factorial)^3 ≤ 6*(X^12*outer 0 n) := by
    apply (mul_le_mul_of_nonneg_right small (pow_nonneg div _)).trans
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left room (by norm_num)
  change (bandR B (r+1))^2*((n.factorial:ℝ)/r.factorial)^6 ≤ 36*X^24*(outer 0 n)^2
  calc
    _ = (bandR B (r+1)*((n.factorial:ℝ)/r.factorial)^3)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ lower prod 2
    _ = _ := by ring

lemma fixed {b : ℝ} (bp : 0<b) (k : ℕ) : ∀ᶠ n in atTop, bandR (base n) k ≤ exp (b*F n) := by
  let C : ℝ := 6*((k+3).factorial:ℝ)^3
  have cp : 0<C := by dsimp [C]; positivity
  have raw := (((shift_log 2).mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))).div factorial_scale (by norm_num : (1:ℝ)≠0))
  have tiny : Tendsto (fun n => L (n+2)/F n) atTop (𝓝 0) := by
    apply Tendsto.congr' _ (by simpa using raw)
    filter_upwards [eventually_ge_atTop 2] with n p
    have nr : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
    have lp : L n≠0 := (log_pos nr).ne'
    change (L (n+2)/L n*(n:ℝ)⁻¹)/(F n/deltaScale n)=_
    unfold deltaScale; field_simp [lp,show (n:ℝ)≠0 by linarith] <;> ring
  have rate := ((tendsto_const_nhds (x:=log C)).mul (tendsto_inv_atTop_zero.comp F_top)).add ((tendsto_const_nhds (x:=(5:ℝ))).mul tiny)
  filter_upwards [rate.eventually (gt_mem_nhds (by simpa using bp : log C*0+5*0<b)),F_top.eventually_gt_atTop 0] with n h fp
  have s : (log C+5*L (n+2))/F n<b := by simpa only [Function.comp_apply,add_div,mul_div_assoc,div_eq_mul_inv,add_mul,mul_assoc] using h
  have lg := (div_lt_iff₀ fp).mp s
  have p : 0 < ((n+2:ℕ):ℝ) := by positivity
  have id : log (C*base n)=log C+5*L (n+2) := by rw [log_mul cp.ne' (by unfold base; positivity),base,log_pow]; simp [L]
  have bn := admissible n
  have lb : 4 ≤ start (base n) (k+1) := bn.trans (base_le (by linarith) _)
  have rr : bandR (base n) k ≤ C*base n := by
    change 3*(start (base n) (k+1)+1)≤_
    have ec : C*base n=6*start (base n) (k+1) := by dsimp [C,start,FactorialLadder.radius]; ring
    rw [ec]; linarith
  exact rr.trans ((log_le_iff_le_exp (mul_pos cp (by linarith : 0<base n))).mp (by rw [id]; linarith))

end
end BandArea

namespace LocalizedBands
open PlanarExcursion
open PointHitting (length)
noncomputable section

theorem sum (s : Finset Site) (n : ℕ) (R U : ℕ → ℝ) (P : Site → Site → ℝ)
    (pos : ∀ i < n, 0≤U i) (hr : ∀ i < n, 1≤R i)
    (cover : ∀ x∈s, ∀ y∈s, P x y=0 ∨ ∃ i < n, length (x-y)<R i ∧ P x y≤U i) :
    ∑ x∈s, ∑ y∈s, P x y ≤ (s.card:ℝ)*∑ i∈Finset.range n, 25*(R i)^2*U i := by
  classical
  have row (x : Site) (hx : x∈s) :
      ∑ y∈s,P x y ≤ ∑ i∈Finset.range n, 25*(R i)^2*U i := by
    calc
      _ ≤ ∑ y∈s, ∑ i∈Finset.range n, if length (x-y)<R i then U i else 0 := by
        apply Finset.sum_le_sum; intro y hy
        have nn (i) (hi : i∈Finset.range n) : 0≤ (if length (x-y)<R i then U i else 0) := by
          split <;> first | exact pos i (Finset.mem_range.mp hi) | rfl
        rcases cover x hx y hy with zero | ⟨i,hi,id,ub⟩
        · rw [zero]; exact Finset.sum_nonneg nn
        · exact ub.trans (by simpa only [if_pos id] using Finset.single_le_sum nn (Finset.mem_range.mpr hi))
      _ = ∑ i∈Finset.range n, ∑ y∈s, if length (x-y)<R i then U i else 0 := Finset.sum_comm
      _ ≤ _ := by
        apply Finset.sum_le_sum; intro i hi
        calc
          _ = ∑ _y ∈ NearSites.near s x (R i), U i := by rw [NearSites.near,Finset.sum_filter]
          _ = _ := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (NearSites.bound s x (hr i (Finset.mem_range.mp hi))) (pos i (Finset.mem_range.mp hi))
  simpa using Finset.sum_le_sum row

lemma find {R : ℕ → ℝ} {r₀ n : ℕ} {d : ℝ} (small : R r₀≤d) (large : d<R n) (le : r₀≤n) :
    ∃ i, r₀ ≤ i ∧ i < n ∧ R i≤d ∧ d<R (i+1) := by
  classical
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  induction k with
  | zero => exact (small.not_gt large).elim
  | succ k ih =>
    by_cases within : d<R (r₀+k)
    · obtain ⟨i,lo,hi,b,c⟩ := ih within (by omega)
      exact ⟨i,lo,by omega,b,c⟩
    · exact ⟨r₀+k,by omega,by omega,le_of_not_gt within,large⟩

end
end LocalizedBands

namespace WideBandTotal
open Filter Set MeasureTheory Real PlanarExcursion WindowLaw WindowProfiles SuccessfulWalk
open RadiusCalibration BandGeometry SuccessfulChain BranchScaling
open PointHitting (length)
open scoped Topology
noncomputable section

theorem bound {ζ ε b : ℝ} (hp : 0<ζ) (hz : ζ<6) (bp : 0<b) (K : ℕ) (a : ℕ → ℕ)
    (hw : ∀ᶠ n in atTop, near ζ (n+1) (a n)) :
    ∀ᶠ n in atTop, let N := WideLocalClockScale.disc 0 n
      let H := success ζ 0 n (a n)
      WideScreenMiddle.middle ζ ε 0 n (a n) K (exp (b*F n)) ≤
        16200*(n:ℝ)*((n+4:ℕ):ℝ)^46*(outer 0 n)^2*N^2*H^2 := by
  classical
  obtain ⟨k,est⟩ := WideBandPair.upper (ε:=ε) hp hz K a hw
  filter_upwards [est,BandArea.fixed bp k,eventually_ge_atTop k] with n est fixed nk
  let M := WideSmallClockQuota.size 0 n
  let N := WideLocalClockScale.disc 0 n
  let s := WideScreenGrid.box M
  let H := success ζ 0 n (a n)
  let E := WideCompactOrigin.event ζ ε 0 n (a n) K
  let R := bandR (base n)
  let X : ℝ := ((n+4:ℕ):ℝ)
  let U (r : ℕ) := 18*X^22*((n.factorial:ℝ)/r.factorial)^6*H^2
  let P (x y : Site) := if exp (b*F n)≤length (x-y) ∧ length (x-y)≤2*(outer 0 n+1) then μ.real (E x ∩ E y) else 0
  have rad (r : ℕ) : 1≤R r := by
    have p := (admissible n).trans (FactorialLadder.base_le (by linarith [admissible n] : 0≤base n) (r+3))
    change 4≤LadderRoutes.start (base n) (r+1) at p
    change 1≤3*(_+1); linarith
  have cover (x y : Site) : P x y=0 ∨ ∃ i<n, length (x-y)<R (i+1) ∧ P x y≤U i := by
    unfold P; split_ifs with h
    · right
      have cap : length (x-y)<R n := by
        apply h.2.trans_lt
        simpa [outer,R] using min_sep (admissible n) n
      obtain ⟨r,kr,rn,lo,hi⟩ := LocalizedBands.find (fixed.trans h.1) cap nk
      exact ⟨r,rn,hi,est r kr rn x y lo hi⟩
    · exact Or.inl rfl
  have row := LocalizedBands.sum s n (fun i => R (i+1)) U P (fun i _ => by dsimp [U]; positivity)
    (fun i _ => rad _) (fun x _ y _ => cover x y)
  let C := 16200*X^46*(outer 0 n)^2*H^2
  have each (i : ℕ) (hi : i∈Finset.range n) : 25*(R (i+1))^2*U i ≤ C := by
    have area := BandArea.radius i n (Nat.le_of_lt (Finset.mem_range.mp hi))
    have mul := mul_le_mul_of_nonneg_right area (by positivity : 0≤450*X^22*H^2)
    change 25*(bandR (base n) (i+1))^2*(18*X^22*((n.factorial:ℝ)/i.factorial)^6*H^2)≤16200*X^46*(outer 0 n)^2*H^2
    change _ ≤ 36*X^24*(outer 0 n)^2*(450*X^22*H^2) at mul
    convert mul using 1 <;> ring
  have sCard : (s.card:ℝ) ≤ N^2 := by
    change ((WideScreenGrid.box M).card:ℝ) ≤ N^2
    rw [WideScreenGrid.card,Nat.cast_pow,show N=(M:ℝ) from (WideSmallClockQuota.cast_size 0 n).symm]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.div_le_self M 8) 2
  have sum := (Finset.sum_le_sum each)
  have sc : (∑ i∈Finset.range n, 25*(R (i+1))^2*U i) ≤ (n:ℝ)*C := by simpa using sum
  change (∑ x∈s, ∑ y∈s, P x y) ≤ _
  apply row.trans
  apply (mul_le_mul_of_nonneg_left sc (Nat.cast_nonneg s.card)).trans
  apply (mul_le_mul_of_nonneg_right sCard (by dsimp [C]; positivity : 0≤(n:ℝ)*C)).trans_eq
  dsimp only [C,X,N,H]; ring

end
end WideBandTotal

namespace ClockLoss
open Filter Real
open scoped Topology
noncomputable section

def loss (n : ℕ) := (16200*512^2:ℝ)*n*((n+4:ℕ):ℝ)^46/(((n+2:ℕ):ℝ)^128)

lemma loss_nonneg (n : ℕ) : 0≤loss n := by unfold loss; positivity

lemma loss_limit : Tendsto loss atTop (𝓝 0) := by
  let C : ℝ := (16200*512^2)*2^46
  have l := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _ => (0:ℝ)) (h:=fun n : ℕ => C*((n+2:ℕ):ℝ)⁻¹) tendsto_const_nhds
    (by simpa [Function.comp_def] using (tendsto_const_nhds (x:=C)).mul l) loss_nonneg
  intro n
  let Y : ℝ := ((n+2:ℕ):ℝ)
  let X : ℝ := ((n+4:ℕ):ℝ)
  have yp : 1≤Y := by dsimp [Y]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have xp : 0≤X := by dsimp [X]; positivity
  have ratio : X≤2*Y := by dsimp [X,Y]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have nr : (n:ℝ)≤Y := by dsimp [Y]; push_cast; linarith
  have m := mul_le_mul nr (pow_le_pow_left₀ xp ratio 46) (pow_nonneg xp _) (by linarith)
  have bound := mul_le_mul_of_nonneg_left m (by norm_num : (0:ℝ)≤16200*512^2)
  rw [mul_pow] at bound
  change (16200*512^2:ℝ)*n*X^46/Y^128 ≤ C*Y⁻¹
  apply (div_le_iff₀ (pow_pos (by linarith : 0<Y) _)).mpr
  calc
    _ ≤ C*Y^47 := by dsimp [C]; calc
                        _ = (16200*512^2:ℝ)*(n*X^46) := by ring
                        _ ≤ _ := bound
                        _ = _ := by ring
    _ ≤ C*Y^127 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ yp (by decide : 47≤127)) (by dsimp [C]; positivity)
    _ = _ := by rw [show (128:ℕ)=127+1 by decide,pow_succ]; field_simp [show Y≠0 by linarith]

end
end ClockLoss

namespace WideEarly
open Filter Set MeasureTheory Real PlanarExcursion WindowLaw WindowProfiles SuccessfulWalk
open RadiusCalibration SuccessfulChain BranchScaling
open scoped Topology
noncomputable section

open ClockLoss

theorem negligible {ζ ε b : ℝ} (hp : 0<ζ) (hz : ζ<6) (ep : 0<ε) (bp : 0<b) (K : ℕ) (a : ℕ → ℕ)
    (hw : ∀ᶠ n in atTop, near ζ (n+1) (a n)) :
    Tendsto (fun n => WideScreenMiddle.middle ζ ε 0 n (a n) K (exp (b*F n))/(WideScreenMean.mean ζ ε 0 n (a n) K)^2) atTop (𝓝 0) := by
  have pp := (tendsto_add_atTop_nat 1).eventually (WindowSum.parent_pos hp)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => (0:ℝ)) tendsto_const_nhds loss_limit
  · filter_upwards with n
    apply div_nonneg _ (sq_nonneg _)
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> first | exact measureReal_nonneg | rfl
  · filter_upwards [WideBandTotal.bound (ε:=ε) hp hz bp K a hw,WideScreenMean.lower hp ep 0 K a hw,hw,pp] with n joint low wr pp
    let H := success ζ 0 n (a n)
    let N := WideLocalClockScale.disc 0 n
    let R := outer 0 n
    let Y : ℝ := ((n+2:ℕ):ℝ)
    let X : ℝ := ((n+4:ℕ):ℝ)
    have yp : 0<Y := by dsimp [Y]; positivity
    have eq : N=Y^64*R := by simp [N,Y,R,WideLocalClockScale.disc]
    have hpos : 0<H := SuccessfulChain.pos hp 0 n (a n) (pp _ wr)
    have np : 0<N := WideLocalClockScale.disc_pos 0 n
    have lowP : 0<N^2*H/512 := div_pos (mul_pos (sq_pos_of_pos np) hpos) (by norm_num)
    have mp := lowP.trans_le low
    apply (div_le_iff₀ (sq_pos_of_pos mp)).mpr
    apply joint.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lowP.le low 2) (loss_nonneg n))
    change 16200*(n:ℝ)*X^46*R^2*N^2*H^2 ≤ (16200*512^2*(n:ℝ)*X^46/Y^128)*(N^2*H/512)^2
    rw [eq]
    apply le_of_eq
    field_simp [yp.ne'] <;> ring

theorem early {c : ℝ} (hc : 0<c) (hs : c<2/3) :
    Tendsto (fun n => μ.real (ExcursionCover.early c (WideSmallClockQuota.size 0 n))) atTop (𝓝 0) := by
  obtain ⟨ζ,ε,b,K,gap,hz,ep,bp,kp,reduce⟩ := WideScreenMiddle.reduction hc hs 0
  have hp : 0<ζ := by linarith
  exact reduce (negligible hp hz ep bp K _ (Eventually.of_forall fun n => round_near hp (by omega)))

end
end WideEarly

namespace OMA.R_Erdos1164_erdos_1164_variants_dembo_peres_rosen_zeitouni_R2

open MeasureTheory Filter Erdos1164 Erdos1165
open scoped ProbabilityTheory Topology

/-- Spatial covering law. The walk covers the inner disc before leaving a much
larger disc. Its outer radius has logarithm asymptotic to a/2 times log² n. -/
def H1 : Prop :=
  let X := fun k (s : ℕ → ℤ × ℤ) => s k
  let μ := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond Measure.count steps)
  ∀ a : ℝ, 0 < a →
    Tendsto (fun n : ℕ ↦ (μ {ω | ∃ m : ℕ, Covers X m ω (openDisc n) ∧
      ∀ k ≤ m, position X k ω ∈ openDisc ⌊Real.exp (a / 2 * Real.log n ^ 2)⌋₊}).toReal)
      atTop (𝓝 (Real.exp (-4 / a)))

/-- Diffusive scale of the maximum displacement. By the given deadline the walk
has exited the smaller outer disc and stayed inside the larger one with
probability tending to one. This estimate involves no covering event. -/
def H2 : Prop :=
  let X := fun k (s : ℕ → ℤ × ℤ) => s k
  let μ := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond Measure.count steps)
  ∀ a t b : ℝ,
    0 < a → a < t → t < b →
    Tendsto (fun n : ℕ ↦ (μ {ω |
      (∀ k ≤ ⌊Real.exp (t * Real.log n ^ 2)⌋₊,
        position X k ω ∈ openDisc ⌊Real.exp (a / 2 * Real.log n ^ 2)⌋₊) ∨
      (∃ k ≤ ⌊Real.exp (t * Real.log n ^ 2)⌋₊,
        position X k ω ∉ openDisc ⌊Real.exp (b / 2 * Real.log n ^ 2)⌋₊)}).toReal)
      atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @Erdos1164.erdos_1164.variants.dembo_peres_rosen_zeitouni := by
  intro hSpace hScale Ω _ _ X hX t ht
  -- Transfer to increment paths, as in the first reduction by @tkaiman.
  let Path := ℕ → ℤ × ℤ
  let coord := fun k (s : Path) => s k
  let μ := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond Measure.count steps)
  let Φ := fun (ω : Ω) k => X k ω
  have hΦ : Measurable Φ := measurable_pi_lambda _ hX.measurable
  have hmap : (ℙ : Measure Ω).map Φ = μ := by
    rw [hX.indep.map_fun_eq_infinitePi_map hX.measurable]
    dsimp [μ]
    congr 1
    ext k : 1
    exact hX.isUniform k
  have : IsProbabilityMeasure μ := hmap ▸ Measure.isProbabilityMeasure_map hΦ.aemeasurable
  have measurableCovers (m n : ℕ) : MeasurableSet {s : Path | Covers coord m s (openDisc n)} := by
    change MeasurableSet {s : Path | ∀ x ∈ openDisc n, ∃ k ≤ m, position coord k s = x}
    have hpos (k : ℕ) : Measurable (position coord k) := by
      unfold position coord
      fun_prop
    simp only [Set.ofPred_forall, Set.ofPred_exists, Set.ofPred_and]
    measurability
  let deadline (n : ℕ) := ⌊Real.exp (t * Real.log n ^ 2)⌋₊
  let inside (a : ℝ) (n k : ℕ) (ω : Path) :=
    position coord k ω ∈ openDisc ⌊Real.exp (a / 2 * Real.log n ^ 2)⌋₊
  let spatial (a : ℝ) (n : ℕ) : Set Path :=
    {ω | ∃ m : ℕ, Covers coord m ω (openDisc n) ∧ ∀ k ≤ m, inside a n k ω}
  let timed (n : ℕ) : Set Path := {ω | Covers coord (deadline n) ω (openDisc n)}
  let bad (a b : ℝ) (n : ℕ) : Set Path :=
    {ω | (∀ k ≤ deadline n, inside a n k ω) ∨ (∃ k ≤ deadline n, ¬ inside b n k ω)}
  let F (s : ℝ) := Real.exp (-4 / s)
  have transfer (n : ℕ) :
      ℙ {ω | Covers X (deadline n) ω (openDisc n)} = μ (timed n) := by
    rw [← hmap, Measure.map_apply hΦ (measurableCovers _ _)]
    rfl
  change Tendsto (fun n ↦ (ℙ {ω | Covers X (deadline n) ω (openDisc n)}).toReal) atTop (𝓝 (F t))
  simp only [transfer]
  have cont : ContinuousAt F t :=
    Real.continuous_exp.continuousAt.comp (continuousAt_const.div continuousAt_id ht.ne')
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp cont (ε / 4) (by linarith)
  let d := min (t / 2) (δ / 2)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  have hdt : d ≤ t / 2 := min_le_left _ _
  have hδd : d < δ := lt_of_le_of_lt (show d ≤ δ / 2 from min_le_right _ _) (by linarith)
  let a := t - d
  let b := t + d
  have ha : 0 < a := by dsimp [a]; linarith
  have hat : a < t := by dsimp [a]; linarith
  have htb : t < b := by dsimp [b]; linarith
  have hFa := hclose (x := a) (by rw [Real.dist_eq, abs_lt]; dsimp [a]; constructor <;> linarith)
  have hFb := hclose (x := b) (by rw [Real.dist_eq, abs_lt]; dsimp [b]; constructor <;> linarith)
  have lo : Tendsto (fun n ↦ (μ (spatial a n)).toReal) atTop (𝓝 (F a)) := hSpace a ha
  have hi : Tendsto (fun n ↦ (μ (spatial b n)).toReal) atTop (𝓝 (F b)) :=
    hSpace b (lt_trans ht htb)
  have err : Tendsto (fun n ↦ (μ (bad a b n)).toReal) atTop (𝓝 0) := hScale a t b ha hat htb
  obtain ⟨L, hL⟩ := Metric.tendsto_atTop.mp lo (ε / 4) (by linarith)
  obtain ⟨U, hU⟩ := Metric.tendsto_atTop.mp hi (ε / 4) (by linarith)
  obtain ⟨B, hB⟩ := Metric.tendsto_atTop.mp err (ε / 4) (by linarith)
  refine ⟨max (max L U) B, fun n hn => ?_⟩
  have hl := hL n (by omega)
  have hu := hU n (by omega)
  have he := hB n (by omega)
  have inclLo : spatial a n ⊆ timed n ∪ bad a b n := by
    rintro ω ⟨m, hcov, hstay⟩
    by_cases hm : m ≤ deadline n
    · left
      intro x hx
      obtain ⟨k, hk, heq⟩ := hcov x hx
      exact ⟨k, hk.trans hm, heq⟩
    · exact Or.inr (Or.inl fun k hk => hstay k (hk.trans (by omega)))
  have inclHi : timed n ⊆ spatial b n ∪ bad a b n := by
    intro ω hcov
    by_cases hstay : ∀ k ≤ deadline n, inside b n k ω
    · exact Or.inl ⟨deadline n, hcov, hstay⟩
    · push Not at hstay
      exact Or.inr (Or.inr hstay)
  have probBound {A C D : Set Path} (h : A ⊆ C ∪ D) :
      (μ A).toReal ≤ (μ C).toReal + (μ D).toReal := by
    exact (measureReal_mono (μ := μ) h).trans (measureReal_union_le _ _)
  have hpLo := probBound inclLo
  have hpHi := probBound inclHi
  rw [Real.dist_eq, abs_lt] at hl hu he hFa hFb ⊢
  constructor <;> linarith

end OMA.R_Erdos1164_erdos_1164_variants_dembo_peres_rosen_zeitouni_R2

namespace DiscExit
noncomputable section

def energy (x y : ℝ) := x^2 + y^2

def average (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (f (x+1) y + f (x-1) y + f x (y+1) + f x (y-1)) / 4

def inside (R x y : ℝ) : ℝ := if energy x y < R^2 then 1 else 0

def expected (R : ℝ) (f : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, x, y => f x y
  | m+1, x, y => if energy x y < R^2 then average (expected R f m) x y else f x y

private lemma avg_energy (x y : ℝ) : average energy x y = energy x y + 1 := by
  unfold average energy
  ring

private lemma avg_mono {f g : ℝ → ℝ → ℝ} (h : ∀ x y, f x y ≤ g x y) (x y : ℝ) :
    average f x y ≤ average g x y := by
  unfold average
  gcongr <;> apply h

private lemma expected_mono (R : ℝ) {f g : ℝ → ℝ → ℝ} (h : ∀ x y, f x y ≤ g x y)
    (m : ℕ) (x y : ℝ) : expected R f m x y ≤ expected R g m x y := by
  induction m generalizing x y with
  | zero => exact h x y
  | succ m ih =>
    simp only [expected]
    split
    · exact avg_mono ih x y
    · exact h x y

private lemma expected_const (R c : ℝ) (m : ℕ) (x y : ℝ) :
    expected R (fun _ _ => c) m x y = c := by
  induction m generalizing x y with
  | zero => rfl
  | succ m ih => simp [expected, average, ih]; ring_nf; simp

private lemma prob_le_one (R : ℝ) (m : ℕ) (x y : ℝ) : expected R (inside R) m x y ≤ 1 := by
  rw [← expected_const R 1 m x y]
  exact expected_mono R (by intro x y; simp only [inside]; split <;> norm_num) m x y

private lemma energy_upper (R : ℝ) (m : ℕ) (x y : ℝ) :
    expected R energy m x y ≤ energy x y + m := by
  induction m generalizing x y with
  | zero => simp [expected]
  | succ m ih =>
    simp only [expected, Nat.cast_succ]
    split
    · have h := avg_mono ih x y
      have e := avg_energy x y
      unfold average at h e ⊢
      linarith
    · linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma energy_lower (R : ℝ) (m : ℕ) (x y : ℝ) :
    energy x y + m * expected R (inside R) m x y ≤ expected R energy m x y := by
  induction m generalizing x y with
  | zero => simp [expected]
  | succ m ih =>
    by_cases h : energy x y < R^2
    · have havg := avg_mono ih x y
      have hprob := prob_le_one R (m+1) x y
      have he := avg_energy x y
      simp only [expected, if_pos h, Nat.cast_succ] at hprob ⊢
      unfold average at havg hprob he ⊢
      nlinarith
    · simp [expected, inside, h]

private lemma overshoot {R x y : ℝ} (hR : 0 ≤ R) (hin : energy x y < R^2) :
    energy (x+1) y ≤ (R+1)^2 ∧ energy (x-1) y ≤ (R+1)^2 ∧
    energy x (y+1) ≤ (R+1)^2 ∧ energy x (y-1) ≤ (R+1)^2 := by
  unfold energy at *
  have hx : x^2 ≤ R^2 := by nlinarith [sq_nonneg y]
  have hy : y^2 ≤ R^2 := by nlinarith [sq_nonneg x]
  have ax : |x| ≤ R := (sq_le_sq₀ (abs_nonneg x) hR).mp (by simpa using hx)
  have ay : |y| ≤ R := (sq_le_sq₀ (abs_nonneg y) hR).mp (by simpa using hy)
  rw [abs_le] at ax ay
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

private lemma energy_cap {R : ℝ} (hR : 0 ≤ R) (m : ℕ) (x y : ℝ) (h : energy x y ≤ (R+1)^2) :
    expected R energy m x y ≤ (R+1)^2 := by
  induction m generalizing x y with
  | zero => exact h
  | succ m ih =>
    simp only [expected]
    split
    next hi =>
      obtain ⟨ha,hb,hc,hd⟩ := overshoot hR hi
      unfold average
      linarith [ih _ _ ha, ih _ _ hb, ih _ _ hc, ih _ _ hd]
    next => exact h

private lemma energy_on_exit (R : ℝ) (m : ℕ) (x y : ℝ) :
    R^2 * (1 - expected R (inside R) m x y) ≤ expected R energy m x y := by
  induction m generalizing x y with
  | zero =>
    simp only [expected, inside]
    split
    · simp [energy, add_nonneg, sq_nonneg]
    · linarith
  | succ m ih =>
    simp only [expected]
    split
    · have h := avg_mono ih x y
      unfold average at h ⊢
      linarith
    next hi => simp [inside, hi]; linarith

/-- At the origin the exit probability by step m is at most m/R² and the
survival probability is at most (R+1)²/m. The product form includes m = 0. -/
theorem finite_exit_bounds (R : ℝ) (hR : 0 ≤ R) (m : ℕ) :
    R^2 * (1 - expected R (inside R) m 0 0) ≤ m ∧
    m * expected R (inside R) m 0 0 ≤ (R+1)^2 := by
  have hu := energy_upper R m 0 0
  have hl := energy_lower R m 0 0
  have hc := energy_cap hR m 0 0 (by simp [energy, sq_nonneg])
  have he := energy_on_exit R m 0 0
  simp only [energy, zero_pow (by decide : 2 ≠ 0), zero_add] at hu hl
  exact ⟨he.trans hu, hl.trans hc⟩

open Filter
open scoped Topology

/-- The unrounded exponential scales in the cover-time reduction. -/
def scale (c : ℝ) (n : ℕ) := Real.exp (c * Real.log n ^ 2)

private lemma scale_top {c : ℝ} (hc : 0 < c) : Tendsto (scale c) atTop atTop := by
  have h : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact Real.tendsto_exp_atTop.comp ((h.atTop_mul_atTop₀ h).const_mul_atTop hc) |>.congr
    (fun n => by simp [scale, pow_two])

private lemma scale_ratio {c d : ℝ} (hcd : c < d) :
    Tendsto (fun n => scale c n / scale d n) atTop (𝓝 0) := by
  apply (scale_top (sub_pos.mpr hcd)).inv_tendsto_atTop.congr
  intro n
  simp only [Pi.inv_apply, scale, ← Real.exp_neg, ← Real.exp_sub]
  congr 1
  ring

private lemma scale_half_sq (c : ℝ) (n : ℕ) : scale (c/2) n ^ 2 = scale c n := by
  simp only [scale, pow_two, ← Real.exp_add]
  congr 1
  ring

/-- The error bound for the rounded radii and deadline used in the problem. -/
theorem rounded_scale_error {a t b : ℝ} (ha : 0 < a) (hat : a < t) (htb : t < b) :
    Tendsto (fun n =>
      ((⌊scale (a/2) n⌋₊ : ℝ) + 1)^2 / (⌊scale t n⌋₊ : ℝ) +
      (⌊scale t n⌋₊ : ℝ) / (⌊scale (b/2) n⌋₊ : ℝ)^2) atTop (𝓝 0) := by
  have ht := ha.trans hat
  have hb := ht.trans htb
  have hnorm (c : ℝ) (hc : 0 < c) :
      Tendsto (fun n => (⌊scale c n⌋₊ : ℝ) / scale c n) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp (scale_top hc)
  have hplus : Tendsto (fun n => ((⌊scale (a/2) n⌋₊ : ℝ) + 1) / scale (a/2) n) atTop (𝓝 1) := by
    simpa only [add_div, one_div, add_zero, Pi.inv_apply] using
      (hnorm (a/2) (by positivity)).add (scale_top (c := a/2) (by positivity)).inv_tendsto_atTop
  have h1 := ((hplus.pow 2).div (hnorm t ht) one_ne_zero).mul (scale_ratio hat)
  have h2 := ((hnorm t ht).div ((hnorm (b/2) (by positivity)).pow 2) (by norm_num)).mul
    (scale_ratio htb)
  apply (show Tendsto _ _ (𝓝 (0 : ℝ)) from by simpa using h1.add h2).congr
  intro n
  have posFloor (c : ℝ) (hc : 0 < c) : (⌊scale c n⌋₊ : ℝ) ≠ 0 := by
    have hs : 1 ≤ scale c n := Real.one_le_exp (by positivity)
    exact_mod_cast (Nat.ne_of_gt (show 0 < ⌊scale c n⌋₊ from Nat.floor_pos.mpr hs))
  have hp (c : ℝ) : scale c n ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hp, posFloor t ht, posFloor (b/2) (by positivity)]
  rw [← scale_half_sq a n, ← scale_half_sq b n]
  ring
open MeasureTheory Erdos1164 Erdos1165
open scoped ENNReal

private abbrev Site := ℤ × ℤ
private abbrev stepLaw : Measure Site := ProbabilityTheory.cond Measure.count steps
private abbrev moves : Finset Site := {(1,0),(-1,0),(0,1),(0,-1)}
private lemma coe_moves : (↑moves : Set Site) = steps := by simp [moves, steps]
private lemma count_moves : Measure.count steps = 4 := by
  rw [← coe_moves, Measure.count_apply_finset]
  have hc : moves.card = 4 := by decide
  simp [hc]
private instance : IsProbabilityMeasure stepLaw :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by rw [count_moves]; norm_num)
    (by rw [count_moves]; norm_num)

private lemma stepLaw_eq : stepLaw = (4 : ℝ≥0∞)⁻¹ •
    (Measure.dirac (1,0) + Measure.dirac (-1,0) + Measure.dirac (0,1) + Measure.dirac (0,-1)) := by
  unfold stepLaw ProbabilityTheory.cond
  rw [count_moves]
  congr 1
  apply Measure.ext_of_singleton
  intro z
  rw [Measure.restrict_apply (measurableSet_singleton _)]
  by_cases h : z ∈ steps
  · have he : {z} ∩ steps = {z} := Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr h)
    rw [he, Measure.count_singleton]
    simp only [steps, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl <;> norm_num [Measure.add_apply, Measure.dirac_apply_of_mem, Measure.dirac_apply']
  · have he : {z} ∩ steps = ∅ := Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_left.mpr h)
    rw [he, measure_empty]
    simp only [steps, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    simp [Measure.add_apply, Measure.dirac_apply', eq_comm, h.1, h.2.1, h.2.2.1, h.2.2.2]

private abbrev paths (m : ℕ) := Fin m → Site
private abbrev pathsLaw (m : ℕ) : Measure (paths m) := Measure.pi fun _ => stepLaw

private def stay (R : ℕ) : (m : ℕ) → Site → Set (paths m)
  | 0, z => { _w | z ∈ openDisc R }
  | m+1, z => { w | z ∈ openDisc R ∧ (fun i => w i.succ) ∈ stay R m (z + w 0) }

private lemma stay_real_iff (R : ℕ) (z : Site) :
    z ∈ openDisc R ↔ energy z.1 z.2 < (R : ℝ)^2 := by
  unfold energy
  change z.1^2 + z.2^2 < (R : ℤ)^2 ↔ _
  constructor <;> intro h <;> exact_mod_cast h

private lemma step_prod (m : ℕ) (s : Set (Site × paths m)) (hs : MeasurableSet s) :
    ((stepLaw.prod (pathsLaw m)) s).toReal =
    (((pathsLaw m) (Prod.mk (1,0) ⁻¹' s)).toReal + ((pathsLaw m) (Prod.mk (-1,0) ⁻¹' s)).toReal +
     ((pathsLaw m) (Prod.mk (0,1) ⁻¹' s)).toReal + ((pathsLaw m) (Prod.mk (0,-1) ⁻¹' s)).toReal) / 4 := by
  conv_lhs => rw [stepLaw_eq, Measure.prod_smul_left]
  simp only [Measure.add_prod, Measure.dirac_prod, Measure.smul_apply, Measure.add_apply,
    Measure.map_apply measurable_prodMk_left hs, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  simp [ENNReal.toReal_add, measure_ne_top]
  ring

private lemma stay_eq (R m : ℕ) (z : Site) : ((pathsLaw m) (stay R m z)).toReal =
    expected R (inside R) m z.1 z.2 := by
  classical
  induction m generalizing z with
  | zero =>
    by_cases hz : z ∈ openDisc R
    · simp [stay, hz, expected, inside, (stay_real_iff R z).mp hz]
    · simp [stay, hz, expected, inside, (stay_real_iff R z).not.mp hz]
  | succ m ih =>
    by_cases hz : z ∈ openDisc R
    · let s : Set (Site × paths m) := {p | p.2 ∈ stay R m (z + p.1)}
      have hs : MeasurableSet s := Set.to_countable s |>.measurableSet
      have pre : stay R (m+1) z = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Site) 0) ⁻¹' s := by
        ext w
        simp [stay, hz, s, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
        rfl
      rw [pre, (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => stepLaw) 0).measure_preimage hs.nullMeasurableSet, step_prod m s hs]
      change (((pathsLaw m) (stay R m (z+(1,0)))).toReal + ((pathsLaw m) (stay R m (z+(-1,0)))).toReal +
        ((pathsLaw m) (stay R m (z+(0,1)))).toReal + ((pathsLaw m) (stay R m (z+(0,-1)))).toReal) / 4 = _
      simp [ih, expected, (stay_real_iff R z).mp hz, average, sub_eq_add_neg]
    · simp [stay, hz, expected, inside, (stay_real_iff R z).not.mp hz]
private abbrev coord (k : ℕ) (w : ℕ → Site) := w k
private abbrev μ := Measure.infinitePi (fun _ : ℕ => stepLaw)
private def survives (R m : ℕ) := {w | ∀ k ≤ m, position coord k w ∈ openDisc R}

private lemma stay_path (R m : ℕ) (z : Site) (w : ℕ → Site) :
    (fun i : Fin m => w i) ∈ stay R m z ↔
      ∀ k ≤ m, z + position coord k w ∈ openDisc R := by
  induction m generalizing z w with
  | zero => simp [stay, position_zero]
  | succ m ih =>
    change (z ∈ openDisc R ∧ (fun i : Fin m => w (i.val+1)) ∈ stay R m (z + w 0)) ↔ _
    rw [ih (z + w 0) (fun k => w (k+1))]
    have shift (k : ℕ) : z + position coord (k+1) w =
        z + w 0 + position coord k (fun j => w (j+1)) := by
      simp only [position, coord, Finset.sum_range_succ' w k]
      abel
    constructor
    · rintro ⟨hz, hh⟩ (_ | k) hk
      · simpa [position_zero] using hz
      · rw [shift]; exact hh k (by omega)
    · intro hh
      refine ⟨by simpa [position_zero] using hh 0 (by omega), fun k hk => ?_⟩
      rw [← shift]; exact hh _ (by omega)

private lemma survives_pre (R m : ℕ) : survives R m =
    (fun (w : ℕ → Site) (i : Fin m) => w i) ⁻¹' stay R m 0 := by
  ext w
  simpa [survives] using (stay_path R m 0 w).symm

private lemma measurable_survives (R m : ℕ) : MeasurableSet (survives R m) := by
  rw [survives_pre]
  exact (Set.to_countable _).measurableSet.preimage (by fun_prop)

private lemma prob_survives (R m : ℕ) : μ.real (survives R m) =
    expected R (inside R) m 0 0 := by
  have hm : μ.map (fun (w : ℕ → Site) (i : Fin m) => w i) = pathsLaw m :=
    (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => stepLaw) Fin.val_injective).trans
      (Measure.infinitePi_eq_pi _)
  rw [measureReal_def, survives_pre, ← Measure.map_apply (by fun_prop) (Set.to_countable _).measurableSet, hm]
  simpa using stay_eq R m 0

/-- The canonical product walk stays inside the smaller radius or leaves the
larger one by the deadline with probability tending to zero. -/
theorem maximum_displacement (a t b : ℝ) (ha : 0 < a) (hat : a < t) (htb : t < b) :
    Tendsto (fun n : ℕ => (μ {w |
      (∀ k ≤ ⌊scale t n⌋₊, position coord k w ∈ openDisc ⌊scale (a/2) n⌋₊) ∨
      (∃ k ≤ ⌊scale t n⌋₊, position coord k w ∉ openDisc ⌊scale (b/2) n⌋₊)}).toReal)
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (rounded_scale_error ha hat htb)
  · intro n; exact ENNReal.toReal_nonneg
  intro n
  let M := ⌊scale t n⌋₊
  let A := ⌊scale (a/2) n⌋₊
  let B := ⌊scale (b/2) n⌋₊
  have floorPos (c : ℝ) (hc : 0 < c) : (0 : ℝ) < (⌊scale c n⌋₊ : ℝ) := by
    exact_mod_cast Nat.floor_pos.mpr (show 1 ≤ scale c n from Real.one_le_exp (by positivity))
  have hM : (0 : ℝ) < M := floorPos _ (ha.trans hat)
  have hB : (0 : ℝ) < B := floorPos (b/2) (by linarith)
  have incl : {w | (∀ k ≤ M, position coord k w ∈ openDisc A) ∨
      (∃ k ≤ M, position coord k w ∉ openDisc B)} ⊆ survives A M ∪ (survives B M)ᶜ := by
    rintro w (h | ⟨k, hk, hx⟩)
    · exact Or.inl h
    · exact Or.inr (fun h => hx (h k hk))
  apply (measureReal_mono (μ := μ) incl).trans
  apply (measureReal_union_le _ _).trans
  rw [measureReal_compl (measurable_survives B M), probReal_univ, prob_survives, prob_survives]
  apply add_le_add
  · apply (le_div_iff₀ hM).mpr
    simpa [mul_comm] using (finite_exit_bounds A (by positivity) M).2
  · apply (le_div_iff₀ (sq_pos_of_pos hB)).mpr
    simpa [mul_comm] using (finite_exit_bounds B (by positivity) M).1

end
end DiscExit

namespace FullCoverLaw
open MeasureTheory Filter Erdos1164 Erdos1165 PlanarExcursion SpatialSubsequence ExcursionCover AnnulusScale
open scoped Topology

private abbrev increment (k : ℕ) (w : Path) := w k

theorem spatial_law : OMA.R_Erdos1164_erdos_1164_variants_dembo_peres_rosen_zeitouni_R2.H1 := by
  intro a ha
  have eq (n : ℕ) : {w | ∃ m : ℕ, Covers increment m w (openDisc n) ∧
        ∀ k ≤ m, position increment k w ∈ openDisc ⌊Real.exp (a/2 * Real.log n ^ 2)⌋₊} = SpatialSubsequence.spatial a n := by
    ext w
    have disc (k : ℕ) : position increment k w ∈ openDisc ⌊Real.exp (a/2 * Real.log n ^ 2)⌋₊ ↔
        E (S 0 k w) < radius a n ^ 2 := by
      simp only [S, zero_add, E, LatticeAnnulus.energy, openDisc, Set.mem_ofPred_eq, radius, far, L]
      constructor <;> intro h <;> exact_mod_cast h
    simp only [SpatialSubsequence.spatial, Set.mem_ofPred_eq, ExcursionCover.cover, SpatialSubsequence.stays, disc]
  simp only [eq]
  exact SpatialInterpolation.extend (fun u hu => SpatialSubsequence.limit WideIndex.size WideIndex.size_top
    (fun _ hc hs => WideEarly.early hc hs) u hu) a ha

end FullCoverLaw

theorem OMA.solution : type_of% @Erdos1164.erdos_1164.variants.dembo_peres_rosen_zeitouni :=
  OMA.R_Erdos1164_erdos_1164_variants_dembo_peres_rosen_zeitouni_R2.main FullCoverLaw.spatial_law DiscExit.maximum_displacement
