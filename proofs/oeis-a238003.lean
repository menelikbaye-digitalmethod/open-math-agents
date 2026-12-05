import OMAStatements.S_oeis_a238003

open Finset Filter
namespace OMA.S_oeis_a238003
noncomputable section

private abbrev support (s : Multiset ℕ) := s.toFinset

private theorem mass (s : Multiset ℕ) : ∑ x ∈ support s, x * s.count x = s.sum := by
  simpa [mul_comm, smul_eq_mul] using (Finset.sum_multiset_count s).symm

private theorem noMark {s : Multiset ℕ} (hs : (merge s).Nodup) {m : ℕ} (hm : 0 < m)
    (h₁ : s.count m = 2) (h₂ : s.count (2*m) = 1) : False := by
  have h := Multiset.inj_on_of_nodup_map (show (s.dedup.map (fun a => a*s.count a)).Nodup from hs)
  have h₃ : m ∈ s := Multiset.count_pos.mp (by omega)
  have h₄ : 2*m ∈ s := Multiset.count_pos.mp (by omega)
  have e := h m (by simpa using h₃) (2*m) (by simpa using h₄)
    (show m*s.count m = (2*m)*s.count (2*m) by rw [h₁,h₂,mul_one,mul_comm])
  omega

private theorem support_bound (s : Multiset ℕ) {t : ℕ} (h : s.sum < t*t) :
    (support s).card ≤ 2*t := by
  let H := support s \ range t
  have hs : H.card * t ≤ s.sum := by
    rw [← mass]
    calc H.card*t = ∑ _ ∈ H, t := by simp
         _ ≤ ∑ x ∈ H, x*s.count x := by
           apply sum_le_sum
           intro x hx
           obtain ⟨hx₁,hx₂⟩ := mem_sdiff.mp hx
           have h₁ : t ≤ x := by simpa using hx₂
           have h₂ : 0 < s.count x := Multiset.count_pos.mpr (by simpa using hx₁)
           nlinarith
         _ ≤ _ := sum_le_sum_of_subset (sdiff_subset)
  have hlow := card_le_card_sdiff_add_card (s := support s) (t := range t)
  simp only [card_range] at hlow
  have ht : 0 < t := by
    by_contra! he
    obtain rfl : t = 0 := by omega
    simp at h
  have : H.card < t := (Nat.mul_lt_mul_right ht).mp (hs.trans_lt h)
  change (support s).card ≤ H.card + t at hlow
  omega

private def dropBlock (s : Multiset ℕ) (a : ℕ) := s.filter (· ≠ a)
private theorem block_split (s : Multiset ℕ) (a : ℕ) :
    dropBlock s a + Multiset.replicate (s.count a) a = s := by
  ext x
  by_cases h : x=a
  · subst x; simp [dropBlock]
  · simp [dropBlock, h, Ne.symm h, Multiset.count_replicate]

private def banned (s : Multiset ℕ) (S : ℕ) :=
  let f := support s
  range 4 ∪ f ∪ f.image (fun j => j/2) ∪ f.image (fun j => S-j) ∪
    f.image (fun j => S-j/2)

/-- A cut gives the two marker sizes m and M/4 - m.  The forbidden choices
are determined by the unmodified background, so decoding uses the same order. -/
private def cuts (s : Multiset ℕ) (M : ℕ) := range (M/16) \ banned s (M/4)

private theorem size_cuts (s : Multiset ℕ) (M : ℕ) :
    M/16 ≤ (cuts s M).card + 4*(support s).card + 4 := by
  have H (f g : Finset ℕ) := card_union_le f g
  have A (f : ℕ → ℕ) := card_image_le (s := support s) (f := f)
  have b : (banned s (M/4)).card ≤ 4+4*(support s).card := by
    unfold banned
    apply le_trans (H _ _)
    calc _ ≤ _ := Nat.add_le_add (H _ _) (A _)
         _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add (H _ _) (A _)) _
         _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (H _ _) (A _)) _) _
         _ = _ := by simp; omega
  have hh := card_le_card_sdiff_add_card (s := range (M/16)) (t := banned s (M/4))
  simp only [card_range] at hh
  change M/16 ≤ (cuts s M).card + _ at hh
  omega

private theorem cut_spec {s : Multiset ℕ} {M m : ℕ} (h : m ∈ cuts s M) :
    let k := M/4-m
    4 ≤ m ∧ 2*m < k ∧ m ∉ s ∧ 2*m ∉ s ∧ k ∉ s ∧ 2*k ∉ s := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
  simp only [mem_range] at h₁
  simp only [banned, mem_union, not_or, mem_range, not_lt] at h₂
  obtain ⟨⟨⟨⟨hm,hm₁⟩,hm₂⟩,hk₁⟩,hk₂⟩ := h₂
  refine ⟨hm, by omega, by simpa using hm₁, ?_, ?_, ?_⟩
  · intro hx; apply hm₂; exact mem_image.mpr ⟨2*m, by simpa using hx, by omega⟩
  · intro hx; apply hk₁; exact mem_image.mpr ⟨M/4-m, by simpa using hx, by omega⟩
  · intro hx; apply hk₂; exact mem_image.mpr ⟨2*(M/4-m), by simpa using hx, by omega⟩

private def gadget (m k r : ℕ) : Multiset ℕ :=
  m ::ₘ m ::ₘ (2*m) ::ₘ k ::ₘ k ::ₘ (2*k) ::ₘ Multiset.replicate r 1

private theorem gadget_sum (m k r : ℕ) : (gadget m k r).sum = 4*(m+k)+r := by
  simp [gadget, Nat.mul_comm]; omega

private def marks (s : Multiset ℕ) : Finset ℕ :=
  (support s).filter fun m => s.count m = 2 ∧ s.count (2*m) = 1

private theorem marker_mem {s : Multiset ℕ} {m : ℕ} :
    m ∈ marks s ↔ s.count m = 2 ∧ s.count (2*m) = 1 := by
  simp only [marks, mem_filter]
  exact ⟨And.right, fun h => ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega)),h⟩⟩

private theorem gadget_marks {s : Multiset ℕ} {M m : ℕ} (hm : m ∈ cuts s M) :
    let k := M/4-m
    let out := s+gadget m k (M%4)
    m ∈ marks out ∧ k ∈ marks out := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := cut_spec hm
  simp only [marker_mem, Multiset.count_add, Multiset.count_eq_zero_of_notMem h₃,
    Multiset.count_eq_zero_of_notMem h₄, Multiset.count_eq_zero_of_notMem h₅,
    Multiset.count_eq_zero_of_notMem h₆, zero_add]
  simp (disch := omega) [gadget, Multiset.count_replicate]
  omega

private theorem few_marks {s : Multiset ℕ} (hs : (merge s).Nodup)
    (a m k r : ℕ) : (marks (dropBlock s a + gadget m k r)).card ≤ 10 := by
  let E : Finset ℕ := {1,m,2*m,k,2*k}
  have he : E.card ≤ 5 := by
    dsimp [E]
    calc _ ≤ _ := card_insert_le _ _
         _ ≤ _ := Nat.add_le_add_right (card_insert_le _ _) _
         _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) _) _
         _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) _) _) _
         _ = _ := by simp
  have hzero {x : ℕ} (hx : x ∉ E) : (gadget m k r).count x = 0 := by
    simp only [E, mem_insert, mem_singleton, not_or] at hx
    simp (disch := grind) [gadget, Multiset.count_replicate]
    grind
  have hsub : marks (dropBlock s a + gadget m k r) ⊆ E ∪ E.image (·/2) := by
    intro j hj
    by_contra h
    obtain ⟨he₁,he₂⟩ := not_or.mp (fun x => h (mem_union.mpr x))
    have hd : 2*j ∉ E := fun hh => he₂ (mem_image.mpr ⟨2*j,hh,by omega⟩)
    obtain ⟨h₁,h₂⟩ := marker_mem.mp hj
    simp only [Multiset.count_add, hzero he₁, hzero hd, add_zero] at h₁ h₂
    have hja : j ≠ a := by rintro rfl; simp [dropBlock] at h₁
    have hda : 2*j ≠ a := by intro e; rw [e] at h₂; simp [dropBlock] at h₂
    simp [dropBlock,hja,hda] at h₁ h₂
    have hjpos : 0 < j := by
      by_contra! H
      obtain rfl : j = 0 := by omega
      simp only [Nat.mul_zero] at h₂
      omega
    exact noMark hs hjpos h₁ h₂
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by
    have := card_image_le (s := E) (f := fun x => x/2); omega))

private def idx (s : Finset ℕ) (x : ℕ) : ℕ := s.sort.idxOf x

private theorem idx_spec {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) :
    idx s x < s.card := by
  rw [idx, ← orderIsoOfFin_symm_apply s rfl ⟨x,hx⟩]
  exact Fin.isLt _

private def atIndex (s : Finset ℕ) {j : ℕ} (h : j < s.card) : ℕ :=
  (s.orderIsoOfFin rfl ⟨j,h⟩).val
private theorem atIndex_mem (s : Finset ℕ) {j : ℕ} (h : j < s.card) :
    atIndex s h ∈ s := (s.orderIsoOfFin rfl ⟨j,h⟩).property
private theorem idx_atIndex (s : Finset ℕ) {j : ℕ} (h : j < s.card) :
    idx s (atIndex s h) = j := by
  let e := s.orderIsoOfFin rfl
  change s.sort.idxOf (e ⟨j,h⟩).val = j
  rw [← orderIsoOfFin_symm_apply s rfl (e ⟨j,h⟩)]
  exact congrArg Fin.val (e.symm_apply_apply _)

private def lookup (s : Finset ℕ) (j : ℕ) := (s.sort[j]?).getD 0
private theorem lookup_idx {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) :
    lookup s (idx s x) = x := by
  simp [lookup, idx, List.getElem?_idxOf (by simpa using hx : x ∈ s.sort)]

private def big (n t : ℕ) : Finset n.Partition := by
  classical
  exact univ.filter fun p => depthOne p.parts ∧
    ∃ a ∈ p.parts, 1024*t ≤ a*p.parts.count a

private abbrev Labels (n : ℕ) := n.Partition × Fin 10 × Fin 10 × Fin 4 × Bool

/-- Recover the removed block and the freely chosen tag from the output partition,
two short marker indices, the remainder modulo four and a factor orientation. -/
private def decode (n L : ℕ) (v : Labels n) : Multiset ℕ × ℕ :=
  let ⟨q,i,j,r,d⟩ := v
  let m := lookup (marks q.parts) i
  let k := lookup (marks q.parts) j
  let M := 4*(m+k)+r
  let bkg := q.parts - gadget m k r
  let z := idx (cuts bkg M) m
  let u := z/L
  (bkg + (if d then Multiset.replicate (M/u) u else Multiset.replicate u (M/u)), z%L)

private theorem big_encoding {n t L : ℕ} (hn : n < t*t) (ht : 1 ≤ t)
    (hL : 0 < L) (hscale : 4*L*L ≤ t) {p : n.Partition} (hp : p ∈ big n t)
    (i : Fin L) : ∃ c : Labels n, decode n L c = (p.parts,i.val) := by
  classical
  obtain ⟨hs,a,ha,hw⟩ := (mem_filter.mp hp).2
  let b := p.parts.count a
  let M := a*b
  let v := dropBlock p.parts a
  have hpab : v + Multiset.replicate b a = p.parts := block_split _ _
  have hev : v.sum + M = n := by
    simpa [p.parts_sum, b, M, Nat.mul_comm, smul_eq_mul] using congrArg Multiset.sum hpab
  have hvnum := support_bound v (t := t) (by omega)
  have hab : 1024*t ≤ M := hw
  have hsqrt : 64*L ≤ M.sqrt := Nat.le_sqrt.mpr (by nlinarith)
  have hmin : min a b ≤ M.sqrt := by
    apply Nat.le_sqrt.mpr
    exact Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
  have hprod := Nat.mul_le_mul hsqrt hmin
  have hsq := Nat.sqrt_le M
  have hnext := size_cuts v M
  have hix : min a b*L+i.val < (cuts v M).card := by
    have hi := i.isLt
    have h1 : 64*(min a b*L) ≤ M := by nlinarith
    have h2 : 64*L ≤ M := hsqrt.trans (Nat.sqrt_le_self _)
    omega
  let m := atIndex _ hix
  let k := M/4-m
  have hm : m ∈ cuts v M := atIndex_mem _ _
  obtain ⟨hm₀,hk₀,-,-,-,-⟩ := cut_spec hm
  have hM : 4*(m+k)+M%4 = M := by dsimp [k]; omega
  let g := gadget m k (M%4)
  let q : n.Partition := ⟨v+g, by
    intro x hx
    obtain hx | hx := Multiset.mem_add.mp hx
    · exact p.parts_pos (Multiset.mem_of_mem_filter hx)
    · simp [g,gadget,Multiset.mem_replicate] at hx; dsimp [k] at *; omega,
    by rw [Multiset.sum_add,show g.sum = _ from gadget_sum m k (M%4),hM,hev]⟩
  obtain ⟨hc₁,hc₂⟩ := gadget_marks hm
  have hc := few_marks hs.2 a m k (M%4)
  change (marks q.parts).card ≤ 10 at hc
  change m ∈ marks q.parts at hc₁
  change k ∈ marks q.parts at hc₂
  let i₁ : Fin 10 := ⟨_, (idx_spec hc₁).trans_le hc⟩
  let i₂ : Fin 10 := ⟨_, (idx_spec hc₂).trans_le hc⟩
  refine ⟨(q,i₁,i₂,⟨M%4,by omega⟩,decide (a ≤ b)),?_⟩
  simp only [decode, i₁,i₂, lookup_idx hc₁,lookup_idx hc₂,hM]
  have hv : q.parts - gadget m k (M%4) = v := by simp [q,g]
  rw [hv, show idx (cuts v M) m = min a b*L+i.val from idx_atIndex _ _]
  have hz : (min a b*L+i.val)/L = min a b := by
    rw [Nat.mul_comm (min a b) L, Nat.mul_add_div hL, Nat.div_eq_of_lt i.isLt,add_zero]
  have hz' : (min a b*L+i.val)%L = i.val := by simp [Nat.mod_eq_of_lt i.isLt]
  rw [hz,hz']
  have ha₀ := p.parts_pos ha
  have hb₀ : 0 < b := Multiset.count_pos.mpr ha
  by_cases h : a ≤ b
  · simp [h, M, Nat.mul_div_cancel_left _ ha₀,hpab]
  · simp [h, min_eq_right (by omega : b ≤ a), M, Nat.mul_div_cancel _ hb₀,hpab]

private theorem big_bound {n t L : ℕ} (hn : n < t*t) (ht : 1 ≤ t)
    (hL : 0 < L) (hscale : 4*L*L ≤ t) :
    (big n t).card * L ≤ Fintype.card n.Partition * 800 := by
  classical
  let f (x : (big n t) × Fin L) := (big_encoding hn ht hL hscale x.1.property x.2).choose
  have hf : Function.Injective f := by
    intro x y h
    have hh := congrArg (decode n L) h
    rw [(big_encoding hn ht hL hscale x.1.property x.2).choose_spec,
        (big_encoding hn ht hL hscale y.1.property y.2).choose_spec] at hh
    exact Prod.ext (Subtype.ext (Nat.Partition.ext (congrArg Prod.fst hh))) (Fin.ext (congrArg Prod.snd hh))
  simpa [Labels, Nat.mul_assoc] using Fintype.card_le_of_injective f hf

private def small (n B : ℕ) : Finset n.Partition := by
  classical
  exact univ.filter fun p => ∀ a ∈ p.parts, a*p.parts.count a < B

private def upper (s : Multiset ℕ) (A : ℕ) := support s \ range A
private def stock {k : ℕ} (v : Fin k → ℕ) := univ.val.map v

private theorem stock_sum {k : ℕ} (v : Fin k → ℕ) : (stock v).sum = ∑ i, v i := rfl

/-- Replace one part from each of k+1 groups by their sum.  It becomes the only
part reaching B, and the k saved summands determine the remaining summand. -/
private theorem small_encoding {n B A k h : ℕ} (_hh : 0 < h) (hB : 0 < B)
    (hA : B ≤ (k+1)*A) {p : n.Partition} (hp : p ∈ small n B)
    (hstock : (k+1)*h ≤ (upper p.parts A).card) (i : Fin (k+1) → Fin h) :
    ∃ (q : n.Partition) (saved : Fin k → Fin B) (v : Fin (k+1) → ℕ),
      (∀ j, v j.castSucc = saved j) ∧
      (∀ j, idx (upper p.parts A) (v j) % h = i j) ∧
      p.parts = q.parts.filter (· < B) + stock v ∧
      (∑ j, v j) = n-(q.parts.filter (· < B)).sum := by
  classical
  let U := upper p.parts A
  have hi (j : Fin (k+1)) : j.val*h+(i j).val < U.card := by
    have ha := Nat.mul_le_mul_right h (show j.val+1 ≤ k+1 by omega)
    have hb := (i j).isLt
    change (k+1)*h ≤ U.card at hstock
    nlinarith
  let v (j : Fin (k+1)) := atIndex U (hi j)
  have hv (j : Fin (k+1)) : v j ∈ U := atIndex_mem _ _
  have hidx (j : Fin (k+1)) : idx U (v j) = j.val*h+(i j).val := idx_atIndex _ _
  have inj : Function.Injective v := by
    intro j l hj
    have eqn := congrArg (idx U) hj
    rw [hidx,hidx] at eqn
    apply Fin.ext
    have hjj := (i j).isLt
    have hll := (i l).isLt
    apply le_antisymm
    · by_contra! he
      have ht := Nat.mul_le_mul_right h he
      nlinarith
    · by_contra! he
      have ht := Nat.mul_le_mul_right h he
      nlinarith
  have hlow (j : Fin (k+1)) : A ≤ v j := by simpa using (mem_sdiff.mp (hv j)).2
  have hmem (j : Fin (k+1)) : v j ∈ p.parts := by simpa using (mem_sdiff.mp (hv j)).1
  have hmax {x : ℕ} (hx : x ∈ p.parts) : x < B := by
    have H := (mem_filter.mp hp).2 x hx
    have H' : 0 < p.parts.count x := Multiset.count_pos.mpr hx
    nlinarith
  have hle : stock v ≤ p.parts := by
    apply (Multiset.le_iff_subset _).mpr
    · intro x hx
      obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hx
      exact hmem _
    · exact Fintype.nodup_map_univ_iff_injective.mpr inj
  let base := p.parts - stock v
  have hsplit : base+stock v = p.parts := Multiset.sub_add_cancel hle
  let S := ∑ j, v j
  have hS : B ≤ S := by
    apply hA.trans
    simpa [S] using (sum_le_sum (s := univ) (f := fun _ : Fin (k+1) => A) (g := v) (fun j _ => hlow j))
  have hmass : base.sum + S = n := by
    simpa [p.parts_sum, stock_sum, S] using congrArg Multiset.sum hsplit
  have hbase {x : ℕ} (hx : x ∈ base) : x ∈ p.parts := by
    rw [← hsplit]; exact Multiset.mem_add.mpr (Or.inl hx)
  let q : n.Partition := ⟨S ::ₘ base, by
    intro x hx; obtain rfl|hh' := Multiset.mem_cons.mp hx
    · omega
    · exact p.parts_pos (hbase hh'),
    by simp; omega⟩
  have hrem : q.parts.filter (· < B) = base := by
    change (S ::ₘ base).filter (· < B) = base
    rw [Multiset.filter_cons_of_neg (p := fun x => x < B) base (by omega : ¬S<B),Multiset.filter_eq_self.mpr
      (fun x hx => hmax (hbase hx))]
  refine ⟨q, fun j => ⟨v j.castSucc,hmax (hmem _)⟩,v,fun _ => rfl,?_,by rw [hrem,hsplit],?_⟩
  · intro j; change idx U (v j) % h = _
    rw [hidx]; simp [Nat.mod_eq_of_lt (i j).isLt]
  · rw [hrem]; change S = _; omega

private theorem small_bound {n B A k h : ℕ} (hh : 0 < h) (hB : 0 < B)
    (hA : B ≤ (k+1)*A) (hstock : ∀ p ∈ small n B, (k+1)*h ≤ (upper p.parts A).card) :
    (small n B).card * h^(k+1) ≤ Fintype.card n.Partition * B^k := by
  classical
  let X := ↥(small n B) × (Fin (k+1) → Fin h)
  have H (x : X) := small_encoding hh hB hA x.1.property (hstock _ x.1.property) x.2
  let f (x : X) := ((H x).choose,(H x).choose_spec.choose)
  have hf : Function.Injective f := by
    intro x y he
    obtain ⟨u,hu,hi,hp,hs⟩ := (H x).choose_spec.choose_spec
    obtain ⟨v,hv,hj,hq,ht⟩ := (H y).choose_spec.choose_spec
    have eq₁ := congrArg Prod.fst he
    have eq₂ := congrArg Prod.snd he
    change (H x).choose = (H y).choose at eq₁
    change (H x).choose_spec.choose = (H y).choose_spec.choose at eq₂
    rw [eq₁] at hp hs
    have hinit (j : Fin k) : u j.castSucc = v j.castSucc := by rw [hu,hv,eq₂]
    have hlast : u (Fin.last k) = v (Fin.last k) := by
      rw [Fin.sum_univ_castSucc] at hs ht
      have eqsum : ∑ j : Fin k, u j.castSucc = ∑ j : Fin k, v j.castSucc := sum_congr rfl (fun j _ => hinit j)
      omega
    have huv : u = v := by
      funext j; exact Fin.lastCases hlast hinit j
    rw [huv] at hp hi
    have eqp : x.1.val = y.1.val := Nat.Partition.ext (hp.trans hq.symm)
    rw [eqp] at hi
    exact Prod.ext (Subtype.ext eqp) (funext (fun j => Fin.ext ((hi j).symm.trans (hj j))))
  simpa [X] using Fintype.card_le_of_injective f hf

/-- A fixed number of summands suffices for the small-block encoding. -/
private def K : ℕ := 16777215
private def W : ℕ := 8192*(K+1)
private def C : ℕ := 2048*W

private theorem compare_powers {a P B c h k : ℕ} (hh : 0 < h) (hb : B ≤ c*h)
    (he : a*h^(k+1) ≤ P*B^k) : a*h ≤ P*c^k := by
  have hw : (a*h)*h^k ≤ (P*c^k)*h^k := calc
    (a*h)*h^k = a*h^(k+1) := by rw [pow_succ',Nat.mul_assoc]
    _ ≤ P*B^k := he
    _ ≤ P*(c*h)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb k)
    _ = _ := by rw [mul_pow, Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right hw (pow_pos hh _)

private theorem small_uniform {n t L : ℕ} (ht : 16384 ≤ t) (hn : (t-1)*(t-1) ≤ n)
    (hL : 0 < L) (hw : W*L ≤ t) :
    (small n (1024*t)).card * L ≤ Fintype.card n.Partition * C^K := by
  classical
  let h := t/W
  let A := t/8192
  have hW : W > 0 := by decide
  have hLh : L ≤ h := (Nat.le_div_iff_mul_le hW).mpr (by simpa [Nat.mul_comm] using hw)
  have hh : 0 < h := by omega
  have hstock (p : n.Partition) (hp : p ∈ small n (1024*t)) :
      (K+1)*h ≤ (upper p.parts A).card := by
    let d := (support p.parts).card
    have hd : n ≤ d * (1024*t) := by
      rw [← p.parts_sum, ← mass]
      simpa [d] using (sum_le_sum (s := support p.parts) (g := fun _ => 1024*t)
        (fun x hx => ((mem_filter.mp hp).2 x (by simpa using hx)).le))
    have h₁ : t*t ≤ 4*n := by
      have he : t-1+1=t := by omega
      nlinarith
    have h₂ : t ≤ 4096*d := by
      apply Nat.le_of_mul_le_mul_right (c := t)
      · nlinarith
      · omega
    have h₃ := Nat.div_mul_le_self t W
    have h₄ := card_le_card_sdiff_add_card (s := support p.parts) (t := range A)
    change d ≤ (upper p.parts A).card + (range A).card at h₄
    rw [card_range] at h₄
    change h * W ≤ t at h₃
    change h * 137438953472 ≤ t at h₃
    change 16777216*h ≤ (upper p.parts A).card
    have hAc : A ≤ t/8192 := le_rfl
    change d ≤ (upper p.parts A).card + A at h₄
    omega
  have hA : 1024*t ≤ (K+1)*A := by change 1024*t ≤ 16777216*(t/8192); omega
  have hb := small_bound (n := n) hh (by omega : 0 < 1024*t) hA hstock
  have ht' : t < (h+1)*W := by
    exact (Nat.div_lt_iff_lt_mul hW).mp (Nat.lt_succ_self h)
  have hB : 1024*t ≤ C*h := by
    have t₂ : (h+1)*W ≤ 2*h*W := Nat.mul_le_mul_right W (by omega)
    dsimp [C]; nlinarith
  exact (Nat.mul_le_mul_left _ hLh).trans (compare_powers hh hB hb)

private def bad (n : ℕ) : Finset n.Partition := by
  classical exact univ.filter fun p => depthOne p.parts

/-- For every prescribed tag count L, the proportion of depth-one partitions is
eventually at most a fixed constant divided by L. -/
private theorem uniform_bound (L : ℕ) (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, (bad n).card*L ≤ Fintype.card n.Partition * (800+C^K) := by
  classical
  let T := 16384 + W*L + 4*L*L
  filter_upwards [eventually_ge_atTop (T*T)] with n hn
  let t := n.sqrt+1
  have hT : T ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have hn₁ : n < t*t := Nat.sqrt_lt.mp (Nat.lt_succ_self _)
  have hn₂ : (t-1)*(t-1) ≤ n := by simpa [t] using Nat.sqrt_le n
  have ht : 16384 ≤ t := by dsimp [t,T] at *; omega
  have hl : 4*L*L ≤ t := by dsimp [t,T] at *; omega
  have hw : W*L ≤ t := by dsimp [t,T] at *; omega
  have HB := big_bound hn₁ (by omega) hL hl
  have HS := small_uniform ht hn₂ hL hw
  have hsub : bad n ⊆ big n t ∪ small n (1024*t) := by
    intro p hp
    by_cases ex : ∃ a ∈ p.parts, 1024*t ≤ a*p.parts.count a
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2,ex⟩)
    · push Not at ex
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ex⟩)
  calc _ ≤ ((big n t).card + (small n (1024*t)).card)*L :=
         Nat.mul_le_mul_right _ ((card_le_card hsub).trans (card_union_le _ _))
       _ ≤ _ := by
         simpa only [Nat.add_mul,Nat.mul_add] using (Nat.add_le_add HB HS)

private theorem limit_of_bound (D : ℕ) (bounds : ∀ L : ℕ, 0 < L →
    ∀ᶠ n : ℕ in atTop, (bad n).card*L ≤ Fintype.card n.Partition * D) :
    type_of% @main := by
  classical
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨L,hL⟩ := exists_nat_gt ((D : ℝ)/ε)
  have hL₀ : 0 < L := by
    have : (0 : ℝ) ≤ (D : ℝ)/ε := by positivity
    exact_mod_cast this.trans_lt hL
  obtain ⟨N,hN⟩ := eventually_atTop.mp (bounds L hL₀)
  refine ⟨N,?_⟩
  intro n hn
  let P := Fintype.card n.Partition
  have hP : 0 < P := Fintype.card_pos
  have hP' : (0:ℝ) < P := by exact_mod_cast hP
  have H := hN n hn
  have hsum : (bad n).card + a n = P :=
    Finset.card_filter_add_card_filter_not (s := univ) (fun p : n.Partition => depthOne p.parts)
  have hr : ((bad n).card:ℝ) * L ≤ (P:ℝ)*(D : ℝ) := by exact_mod_cast H
  have he : (D : ℝ) < L*ε := (div_lt_iff₀ hε).mp hL
  have he' := mul_lt_mul_of_pos_left he hP'
  have hL' : (0:ℝ) < L := by exact_mod_cast hL₀
  have hfrac : ((bad n).card:ℝ) < (P:ℝ)*ε := by
    apply (mul_lt_mul_iff_left₀ hL').mp
    calc _ ≤ _ := hr
         _ < _ := by simpa only [mul_left_comm,mul_comm,mul_assoc] using he'
  have hs : ((bad n).card:ℝ)+(a n:ℝ) = P := by exact_mod_cast hsum
  change dist ((a n : ℝ)/P) 1 < ε
  rw [Real.dist_eq, abs_sub_comm,abs_of_nonneg (by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hP').mpr
    linarith [show (0:ℝ) ≤ (bad n).card by positivity])]
  rw [← div_self hP'.ne', ← sub_div, div_lt_iff₀ hP']
  nlinarith

end
end OMA.S_oeis_a238003

open OMA.S_oeis_a238003 in
theorem OMA.solution : type_of% @OMA.S_oeis_a238003.main :=
  limit_of_bound _ uniform_bound
