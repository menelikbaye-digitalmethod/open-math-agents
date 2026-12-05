import OMAStatements.S_mo_301592

/-! Counterexample at n = 6, r = 3 to the universal shelling question.
The vertex-potential extension is proved by induction; the finite slice
orders and mod-2 edge labels are verified by kernel reduction.
Source: https://mathoverflow.net/questions/301592/
Submitted by FelixGraeber with OpenAI Codex.
-/
open OMA.S_mo_301592
namespace FelixGrid

private theorem three_connected {old : Dir → Prop} {d : Dir → ZMod 2}
    (h : ∀ i, old i → ∃ j, j ≠ i ∧ old j ∧ d i = d j) :
    ∀ i j, old i → old j → d i = d j := by
  intro i j hi hj
  obtain ⟨k,hki,_,hk⟩ := h i hi
  obtain ⟨m,hmj,_,hm⟩ := h j hj
  by_cases hij : i = j
  · rw [hij]
  by_cases hkj : k = j
  · simpa [hkj] using hk
  by_cases hmi : m = i
  · simpa [hmi] using hm.symm
  have hkm : k = m := (show ∀ (i j k m : Fin 3), i ≠ j → k ≠ i → m ≠ j → k ≠ j → m ≠ i → k = m by decide) i j k m hij hki hmj hkj hmi
  exact hk.trans ((congrArg d hkm).trans hm.symm)

/-- On a shellable family, compatible local triangle potentials agree with one
global vertex potential, up to an independently chosen constant per triangle. -/
theorem global_potential {n} (h : Cell n → Dir → ZMod 2) (l : List (Cell n))
    (hs : Eulerian l)
    (hc : ∀ a ∈ l, ∀ b ∈ l, ∀ i j, a i = b i → a j = b j →
      h a i + h a j = h b i + h b j) :
    ∃ p : Dir → Fin n → ZMod 2, ∀ a ∈ l, ∃ t : ZMod 2, ∀ i, p i (a i) = h a i + t := by
  classical
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨hs',hstep⟩ := hs
    obtain ⟨p,hp⟩ := ih hs' (fun b hb c hc' => hc b (by simp [hb]) c (by simp [hc']))
    let old (i : Dir) := ∃ b ∈ l, a i = b i
    let d (i : Dir) := p i (a i) - h a i
    have hconn := @three_connected old d (by
      intro i hi
      obtain ⟨b,hb,hib⟩ := hi
      obtain ⟨c,hc',⟨_,j,k,hjk,hj,hk⟩,hmatch⟩ := hstep b hb
      have hic : a i = c i := hmatch i hib
      obtain ⟨t,ht⟩ := hp c hc'
      have aux (m : Dir) (hmi : m ≠ i) (hm : a m = c m) :
          ∃ v, v ≠ i ∧ old v ∧ d i = d v := by
        refine ⟨m,hmi,⟨c,hc',hm⟩,?_⟩
        have hpair := hc a (by simp) c (by simp [hc']) i m hic hm
        dsimp [d]
        rw [hic,hm,ht,ht]
        exact (show ∀ u v U V t : ZMod 2, u+v=U+V → U+t-u=V+t-v by decide) _ _ _ _ _ hpair
      by_cases hji : j = i
      · exact aux k (hji ▸ hjk.symm) hk
      · exact aux j hji hj)
    obtain ⟨u,hu⟩ : ∃ u : ZMod 2, ∀ i, old i → d i = u := by
      by_cases he : ∃ j, old j
      · obtain ⟨j,hj⟩ := he
        exact ⟨d j, fun i hi => hconn i j hi hj⟩
      · exact ⟨0, fun i hi => (he ⟨i,hi⟩).elim⟩
    let P (i : Dir) (v : Fin n) := if v = a i ∧ ¬ old i then h a i + u else p i v
    refine ⟨P, ?_⟩
    intro b hb
    obtain rfl | hb := List.mem_cons.mp hb
    · refine ⟨u,fun i => ?_⟩
      by_cases hi : old i
      · have hv := hu i hi
        dsimp [d] at hv
        simp [P,hi,sub_eq_iff_eq_add.mp hv,add_comm]
      · simp [P,hi]
    · obtain ⟨t,ht⟩ := hp b hb
      refine ⟨t,fun i => ?_⟩
      have hnot : ¬ (b i = a i ∧ ¬old i) := fun ⟨he,hn⟩ => hn ⟨b,hb,he.symm⟩
      simpa [P,hnot] using ht i

end FelixGrid

namespace FelixGrid

def black (a : Cell 6) : Bool :=
  let s := ((a 0).val / 2 + (a 1).val / 2 + (a 2).val / 2) % 3
  s == 2 || (s == 1 && ((a 0).val + (a 1).val + (a 2).val) % 2 == 1)

def xy (x y : Fin 6) : ZMod 2 :=
  if (x.val/2, y.val/2) ∈ [(0,0),(2,1)] then 1 else 0
def xz (x z : Fin 6) : ZMod 2 :=
  if (x.val/2, z.val/2) ∈ [(1,1),(2,1),(2,2)] then 1 else 0
def yz (y z : Fin 6) : ZMod 2 :=
  if (y.val/2, z.val/2) ∈ [(0,1),(0,2),(2,1)] then 1 else 0

def tags (a : Cell 6) : Dir → ZMod 2 := ![0,xy (a 0) (a 1),xz (a 0) (a 2)]

private theorem box_eta (a : Cell 6) : a = ![a 0,a 1,a 2] := by
  funext i
  fin_cases i <;> rfl

private theorem parity (a : Cell 6) (ha : black a) :
    xy (a 0) (a 1) + xz (a 0) (a 2) = yz (a 1) (a 2) := by
  have e : ∀ x y z : Fin 6, black ![x,y,z] → xy x y + xz x z = yz y z := by decide +kernel
  exact e _ _ _ ((box_eta a) ▸ ha)

private theorem allLines : HasLines black 3 := by
  have h : ∀ (i : Dir) (x y z : Fin 6),
    (Finset.univ.filter (fun t : Fin 6 => black (Function.update ![x,y,z] i t))).card = 3 := by
    decide +kernel
  intro i a
  simpa only [← box_eta] using h i (a 0) (a 1) (a 2)

set_option maxRecDepth 20000 in
private theorem tags_agree {a b : Cell 6} (ha : black a) (hb : black b)
    (i j : Dir) (hi : a i = b i) (hj : a j = b j) :
    tags a i + tags a j = tags b i + tags b j := by
  have hp := parity a ha
  have hq := parity b hb
  have twice : ∀ x : ZMod 2, x + x = 0 := by decide
  fin_cases i <;> fin_cases j
  · rw [twice, twice]
  · change a 0 = b 0 at hi
    change a 1 = b 1 at hj
    simpa [tags] using (congrArg₂ xy hi hj)
  · change a 0 = b 0 at hi
    change a 2 = b 2 at hj
    simpa [tags] using (congrArg₂ xz hi hj)
  · change a 1 = b 1 at hi
    change a 0 = b 0 at hj
    simpa [tags] using (congrArg₂ xy hj hi)
  · rw [twice, twice]
  · change a 1 = b 1 at hi
    change a 2 = b 2 at hj
    change xy (a 0) (a 1) + xz (a 0) (a 2) = xy (b 0) (b 1) + xz (b 0) (b 2)
    rw [hp,hq]
    exact (congrArg₂ yz hi hj)
  · change a 2 = b 2 at hi
    change a 0 = b 0 at hj
    simpa [tags] using (congrArg₂ xz hj hi)
  · change a 2 = b 2 at hi
    change a 1 = b 1 at hj
    change xz (a 0) (a 2) + xy (a 0) (a 1) = xz (b 0) (b 2) + xy (b 0) (b 1)
    rw [add_comm (xz _ _),add_comm (xz _ _)]
    rw [hp,hq]
    exact (congrArg₂ yz hj hi)
  · rw [twice, twice]

def sliceWitness (i : Dir) (t : Fin 6) : List (Cell 6) :=
  match i.val, t.val with
  | 0, 0 => [![0,5,4],![0,5,1],![0,5,0],![0,4,5],![0,4,1],![0,4,0],![0,3,3],![0,3,0],![0,3,2],![0,2,3],![0,2,1],![0,2,2],![0,1,5],![0,1,2],![0,1,4],![0,0,5],![0,0,4],![0,0,3]]
  | 0, 1 => [![1,5,5],![1,5,1],![1,5,0],![1,4,4],![1,4,1],![1,4,0],![1,3,3],![1,3,1],![1,3,2],![1,2,3],![1,2,0],![1,2,2],![1,1,5],![1,1,3],![1,1,4],![1,0,5],![1,0,4],![1,0,2]]
  | 0, 2 => [![2,5,5],![2,5,4],![2,5,2],![2,4,5],![2,4,4],![2,4,3],![2,3,4],![2,3,1],![2,3,0],![2,2,5],![2,2,1],![2,2,0],![2,1,3],![2,1,0],![2,1,2],![2,0,3],![2,0,2],![2,0,1]]
  | 0, 3 => [![3,5,5],![3,5,4],![3,5,3],![3,4,5],![3,4,4],![3,4,2],![3,3,5],![3,3,1],![3,3,0],![3,2,4],![3,2,1],![3,2,0],![3,1,3],![3,1,1],![3,1,2],![3,0,3],![3,0,2],![3,0,0]]
  | 0, 4 => [![4,5,3],![4,5,2],![4,5,0],![4,4,3],![4,4,2],![4,4,1],![4,3,5],![4,3,2],![4,3,4],![4,2,5],![4,2,3],![4,2,4],![4,1,4],![4,1,1],![4,1,0],![4,0,5],![4,0,1],![4,0,0]]
  | 0, 5 => [![5,5,3],![5,5,2],![5,5,1],![5,4,3],![5,4,2],![5,4,0],![5,3,5],![5,3,3],![5,3,4],![5,2,5],![5,2,2],![5,2,4],![5,1,5],![5,1,1],![5,1,0],![5,0,4],![5,0,1],![5,0,0]]
  | 1, 0 => [![5,0,4],![5,0,1],![5,0,0],![4,0,5],![4,0,1],![4,0,0],![3,0,3],![3,0,0],![3,0,2],![2,0,3],![2,0,1],![2,0,2],![1,0,5],![1,0,2],![1,0,4],![0,0,5],![0,0,4],![0,0,3]]
  | 1, 1 => [![5,1,5],![5,1,1],![5,1,0],![4,1,4],![4,1,1],![4,1,0],![3,1,3],![3,1,1],![3,1,2],![2,1,3],![2,1,0],![2,1,2],![1,1,5],![1,1,3],![1,1,4],![0,1,5],![0,1,4],![0,1,2]]
  | 1, 2 => [![5,2,5],![5,2,4],![5,2,2],![4,2,5],![4,2,4],![4,2,3],![3,2,4],![3,2,1],![3,2,0],![2,2,5],![2,2,1],![2,2,0],![1,2,3],![1,2,0],![1,2,2],![0,2,3],![0,2,2],![0,2,1]]
  | 1, 3 => [![5,3,5],![5,3,4],![5,3,3],![4,3,5],![4,3,4],![4,3,2],![3,3,5],![3,3,1],![3,3,0],![2,3,4],![2,3,1],![2,3,0],![1,3,3],![1,3,1],![1,3,2],![0,3,3],![0,3,2],![0,3,0]]
  | 1, 4 => [![5,4,3],![5,4,2],![5,4,0],![4,4,3],![4,4,2],![4,4,1],![3,4,5],![3,4,2],![3,4,4],![2,4,5],![2,4,3],![2,4,4],![1,4,4],![1,4,1],![1,4,0],![0,4,5],![0,4,1],![0,4,0]]
  | 1, 5 => [![5,5,3],![5,5,2],![5,5,1],![4,5,3],![4,5,2],![4,5,0],![3,5,5],![3,5,3],![3,5,4],![2,5,5],![2,5,2],![2,5,4],![1,5,5],![1,5,1],![1,5,0],![0,5,4],![0,5,1],![0,5,0]]
  | 2, 0 => [![5,4,0],![5,1,0],![5,0,0],![4,5,0],![4,1,0],![4,0,0],![3,3,0],![3,0,0],![3,2,0],![2,3,0],![2,1,0],![2,2,0],![1,5,0],![1,2,0],![1,4,0],![0,5,0],![0,4,0],![0,3,0]]
  | 2, 1 => [![5,5,1],![5,1,1],![5,0,1],![4,4,1],![4,1,1],![4,0,1],![3,3,1],![3,1,1],![3,2,1],![2,3,1],![2,0,1],![2,2,1],![1,5,1],![1,3,1],![1,4,1],![0,5,1],![0,4,1],![0,2,1]]
  | 2, 2 => [![5,5,2],![5,4,2],![5,2,2],![4,5,2],![4,4,2],![4,3,2],![3,4,2],![3,1,2],![3,0,2],![2,5,2],![2,1,2],![2,0,2],![1,3,2],![1,0,2],![1,2,2],![0,3,2],![0,2,2],![0,1,2]]
  | 2, 3 => [![5,5,3],![5,4,3],![5,3,3],![4,5,3],![4,4,3],![4,2,3],![3,5,3],![3,1,3],![3,0,3],![2,4,3],![2,1,3],![2,0,3],![1,3,3],![1,1,3],![1,2,3],![0,3,3],![0,2,3],![0,0,3]]
  | 2, 4 => [![5,3,4],![5,2,4],![5,0,4],![4,3,4],![4,2,4],![4,1,4],![3,5,4],![3,2,4],![3,4,4],![2,5,4],![2,3,4],![2,4,4],![1,4,4],![1,1,4],![1,0,4],![0,5,4],![0,1,4],![0,0,4]]
  | 2, 5 => [![5,3,5],![5,2,5],![5,1,5],![4,3,5],![4,2,5],![4,0,5],![3,5,5],![3,3,5],![3,4,5],![2,5,5],![2,2,5],![2,4,5],![1,5,5],![1,1,5],![1,0,5],![0,4,5],![0,1,5],![0,0,5]]
  | _, _ => []

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem allSlices : HasSlices black := by
  intro i t
  refine ⟨sliceWitness i t, ?_, ?_, ?_⟩
  · exact (show ∀ i t, (sliceWitness i t).Nodup by decide +kernel) i t
  · intro a
    have h : ∀ (i : Dir) (t x y z : Fin 6), ![x,y,z] ∈ sliceWitness i t ↔
      black ![x,y,z] ∧ ![x,y,z] i = t := by decide +kernel
    simpa only [← box_eta] using h i t (a 0) (a 1) (a 2)
  · exact (show ∀ i t, CollinearFilling (sliceWitness i t) = true by decide +kernel) i t

private theorem noOrdering : ¬ HasEulerian black := by
  rintro ⟨l,_,hmem,he⟩
  obtain ⟨p,hp⟩ := global_potential tags l he (fun a ha b hb => tags_agree ((hmem a).mp ha) ((hmem b).mp hb))
  obtain ⟨u,hu⟩ := hp ![0,0,4] ((hmem _).mpr (by decide))
  obtain ⟨v,hv⟩ := hp ![0,4,0] ((hmem _).mpr (by decide))
  obtain ⟨w,hw⟩ := hp ![4,0,0] ((hmem _).mpr (by decide))
  have h0 : p 0 0 = u := by simpa [tags] using hu 0
  have h1 : p 1 0 = 1 + u := by simpa [tags,xy] using hu 1
  have h2 : p 0 0 = v := by simpa [tags] using hv 0
  have h3 : p 2 0 = v := by simpa [tags,xz] using hv 2
  have h4 : p 1 0 = w := by simpa [tags,xy] using hw 1
  have h5 : p 2 0 = w := by simpa [tags,xz] using hw 2
  have hu' : u = w := h0.symm.trans (h2.trans (h3.symm.trans h5))
  have hbad : (1 : ZMod 2)+w = w := by calc
    1 + w = 1 + u := by rw [hu']
    _ = w := h1.symm.trans h4
  exact (show ∀ w : ZMod 2, 1+w ≠ w by decide) w hbad

theorem counterexample : ∃ (n r : ℕ) (B : Cell n → Bool),
    3 ≤ r ∧ r ≤ n ∧ HasLines B r ∧ HasSlices B ∧ ¬ HasEulerian B :=
  ⟨6,3,black,by decide,by decide,allLines,allSlices,noOrdering⟩

end FelixGrid

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301592.main) := by
  intro all
  obtain ⟨n,r,B,hr,hrn,hl,hs,he⟩ := FelixGrid.counterexample
  exact he (all n r B hr hrn hl hs)
