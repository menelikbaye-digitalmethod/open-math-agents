import OMAStatements.S_oeis_a102167

namespace OMA.S_oeis_a102167

def block (g : ℕ) : List ℕ :=
  if g < 100 then (List.range 10).map (10*g+·)
  else (List.range 100).map (100*(g-90)+·)

def options (g : ℕ) : List (List ℕ) :=
  if g < 10 then (block g).sublists else [] :: (block g).map fun n => [n]

def endState (q : ℕ) (ns : List ℕ) : ℕ := (ns.flatMap digits).getLastD q

def allowed (s q : ℕ) (ns : List ℕ) : Prop :=
  (q = 10 → ns ≠ [] → (ns.flatMap digits).headD 10 = s) ∧
    (trace q (ns.flatMap digits)).Nodup

inductive Route (s : ℕ) : ℕ → ℕ → List ℕ → ℕ → Prop
  | done (q : ℕ) : Route s 120 q [] q
  | step {g q u : ℕ} {ns tail : List ℕ} (hg : g < 120)
      (choice : ns ∈ options g) (ok : allowed s q ns)
      (next : Route s (g+1) (endState q ns) tail u) : Route s g q (ns ++ tail) u

end OMA.S_oeis_a102167

namespace OMA.S_oeis_a102167

private lemma br_last_append (xs ys : List ℕ) (q : ℕ) :
    (xs++ys).getLastD q = ys.getLastD (xs.getLastD q) := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih => simpa only [List.cons_append, List.getLastD_cons] using ih x

private lemma br_trace_append (q : ℕ) (xs ys : List ℕ) :
    trace q (xs++ys) = trace q xs ++ trace (xs.getLastD q) ys := by
  induction xs generalizing q with
  | nil => simp [trace]
  | cons x xs ih =>
    simp only [List.cons_append, trace, List.getLastD_cons]
    split <;> simp [ih]

private lemma br_digit_bound (n d : ℕ) (h : d ∈ digits n) : d<10 := by
  by_cases hn : n=0
  · simp [digits,hn] at h; omega
  · simp [digits,hn] at h
    exact Nat.digits_lt_base (by decide) h

private lemma br_digits_ne (n : ℕ) : digits n ≠ [] := by
  by_cases h : n=0 <;> simp [digits,h,Nat.digits_ne_nil_iff_ne_zero]

private lemma br_last_lt {ds : List ℕ} (hn : ds≠[]) (hb : ∀d∈ds, d<10) (q : ℕ) :
    ds.getLastD q<10 := by
  cases ds with
  | nil => contradiction
  | cons a t => exact hb _ (by rw [List.getLastD_cons]; exact List.getLastD_mem_cons)

private lemma br_flat_bound (xs : List ℕ) (d : ℕ) (h : d∈xs.flatMap digits) : d<10 := by
  obtain ⟨n,_, hn⟩ := List.mem_flatMap.mp h
  exact br_digit_bound n d hn

private lemma br_flat_ne {xs : List ℕ} (h : xs≠[]) : xs.flatMap digits ≠ [] := by
  obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil h
  simp [List.flatMap_cons, br_digits_ne]

private lemma br_balance {ds : List ℕ} {q : ℕ} (hq : q<10) (hb : ∀d∈ds, d<10) :
    ((trace q ds).map (·%10)).sum + q =
    ((trace q ds).map (·/10)).sum + ds.getLastD q := by
  induction ds generalizing q with
  | nil => simp [trace]
  | cons d ds ih =>
    have hd := hb d (by simp)
    have hh := ih hd (fun k hk => hb k (by simp [hk]))
    simp only [trace,if_pos hq,List.map_cons,List.sum_cons,List.getLastD_cons]
    rw [show (10*q+d)%10=d by omega, show (10*q+d)/10=q by omega]
    omega

private def br_pref (g : ℕ) := if g<100 then g else g-90

-- Each number in one of the three- or four-digit groups has its group's first digram.
private lemma br_common (g : ℕ) (hg : g<120) (hl : 10≤g)
    {n : ℕ} (hn : n∈block g) (q : ℕ) : br_pref g ∈ trace q (digits n) := by
  have test : ∀ j : Fin 120, j.val<10 ∨ (block j).all
      (fun v => (trace 10 (digits v)).contains (br_pref j)) = true := by
    set_option maxRecDepth 20000 in
    set_option maxHeartbeats 600000 in
    decide +kernel
  have hh := (test ⟨g,hg⟩).resolve_left (show ¬g<10 by omega)
  have hm := List.all_eq_true.mp hh n hn
  have he : br_pref g ∈ trace 10 (digits n) := by simpa using hm
  cases hd : digits n with
  | nil => simp [hd, trace] at he
  | cons a ds =>
    simp [hd, trace] at he ⊢
    split <;> simp [he]

private lemma br_choice (g : ℕ) (hg : g<120) (q : ℕ) (ns : List ℕ)
    (hsub : ns.Sublist (block g)) (hn : (trace q (ns.flatMap digits)).Nodup) :
    ns∈options g := by
  by_cases hlo : g<10
  · simpa [options,hlo,List.mem_sublists] using hsub
  · cases ns with
    | nil => simp [options,hlo]
    | cons a more =>
      have ha := hsub.subset (List.mem_cons_self ..)
      cases more with
      | nil => simp [options,hlo,ha]
      | cons b rest =>
        have hb := hsub.subset (show b∈a::b::rest by simp)
        have h1 := br_common g hg (by omega) ha q
        have h2 := br_common g hg (by omega) hb ((digits a).getLastD q)
        rw [List.flatMap_cons, br_trace_append, List.flatMap_cons, br_trace_append] at hn
        exact False.elim ((List.nodup_append.mp hn).2.2 _ h1 _ (List.mem_append_left _ h2) rfl)

private lemma br_go (k g : ℕ) (hg : g+k=120) (s q : ℕ) (xs : List ℕ)
    (sub : xs.Sublist ((List.range' g k).flatMap block))
    (hn : (trace q (xs.flatMap digits)).Nodup)
    (first : q=10 → xs≠[] → (xs.flatMap digits).headD 10=s)
    (last : endState q xs=s) : Route s g q xs s := by
  induction k generalizing g q xs with
  | zero =>
    have he : xs=[] := by simpa using sub
    subst xs
    have hq : q=s := last
    subst q
    simpa [show g=120 by omega] using Route.done (s:=s) s
  | succ k ih =>
    rw [List.range'_succ, List.flatMap_cons] at sub
    obtain ⟨ns,rem,rfl,hns,hr⟩ := List.sublist_append_iff.mp sub
    rw [List.flatMap_append, br_trace_append] at hn
    have nd := List.nodup_append.mp hn
    refine Route.step (by omega) (br_choice g (by omega) q ns hns nd.1) ⟨?_,nd.1⟩
      (ih (g+1) (by omega) (endState q ns) rem hr nd.2.1 ?_ ?_)
    · intro eq ne
      have hf := first eq (by simp [ne])
      have nex := br_flat_ne ne
      rw [List.flatMap_append] at hf
      cases h : ns.flatMap digits with
      | nil => exact (nex h).elim
      | cons _ _ => simpa [h] using hf
    · intro eq ner
      by_cases h : ns=[]
      · subst ns
        simpa using first (by simpa [endState] using eq) (by simpa using ner)
      · have hh := br_last_lt (br_flat_ne h) (br_flat_bound ns) q
        change (ns.flatMap digits).getLastD q = 10 at eq
        omega
    · simpa [endState,List.flatMap_append,br_last_append] using last

private lemma route_of_valid (xs : List ℕ) (h : Valid xs) (hw : xs.sum ≤ 2994) :
    ∃ s < 10, Route s 0 10 xs s := by
  obtain ⟨hs, hp⟩ := h
  have sub : xs.Sublist (List.range 3000) := by
    apply List.sublist_of_subperm_of_pairwise _ (hs.imp Nat.le_of_lt) List.pairwise_le_range
    apply (show xs.Nodup from hs.imp Nat.ne_of_lt).subperm
    intro a ha
    have ha' : a ≤ xs.sum := List.single_le_sum (fun t _ => Nat.zero_le t) a ha
    exact List.mem_range.mpr (by omega)
  have span : (List.range' 0 120).flatMap block = List.range 3000 := by
    set_option maxRecDepth 20000 in
    decide +kernel
  rw [←span] at sub
  have hn := hp.nodup_iff.mpr List.nodup_range
  cases he : xs.flatMap digits with
  | nil =>
    have := hp.length_eq
    simp [he,trace] at this
  | cons a ds =>
    have hb (d) (hd : d∈a::ds) : d<10 := br_flat_bound xs d (he ▸ hd)
    have ha := hb a (by simp)
    have htail := br_balance (ds:=ds) ha (fun k hk => hb k (List.mem_cons_of_mem a hk))
    have pp : (trace a ds).Perm (List.range 100) := by simpa [he,trace] using hp
    have hdiv := (pp.map (· / 10)).sum_eq
    have hmod := (pp.map (· % 10)).sum_eq
    have hval : ((List.range 100).map (· / 10)).sum =
        ((List.range 100).map (· % 10)).sum := by decide +kernel
    refine ⟨a,ha,br_go 120 0 rfl a 10 xs sub hn (by simp [he]) ?_⟩
    simp only [endState, he,List.getLastD_cons]
    omega
end OMA.S_oeis_a102167

namespace OMA.S_oeis_a102167
namespace BaileyCert

def lookup (a : Array ℤ) (i : ℕ) : ℤ := a[i]?.getD 0
def edgePrice (p : ℕ → ℤ) (q : ℕ) (xs : List ℕ) : ℤ :=
  ((trace q (xs.flatMap digits)).map p).sum

private theorem trace_join (q : ℕ) (a b : List ℕ) :
    trace q (a++b) = trace q a ++ trace (a.getLastD q) b := by
  induction a generalizing q with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, trace]
    rw [ih]
    cases xs <;> by_cases h : q < 10 <;> simp [h, List.getLastD]

private theorem price_join (p : ℕ → ℤ) (q : ℕ) (a b : List ℕ) :
    edgePrice p q (a++b) = edgePrice p q a + edgePrice p (endState q a) b := by
  simp [edgePrice, List.flatMap_append, trace_join, endState]

private theorem telescoping (p : ℕ → ℤ) (D : ℤ) (H : ℕ → ℕ → ℤ) (s : ℕ)
    (hstep : ∀ g < 120, ∀ q, q ≤ 10 → ∀ ns ∈ options g, allowed s q ns →
      H (g+1) (endState q ns) ≤ H g q + D*ns.sum - edgePrice p q ns)
    {g q ns u} (route : Route s g q ns u) (hq : q ≤ 10) :
    H 120 u ≤ H g q + D*ns.sum - edgePrice p q ns := by
  induction route with
  | done q => simp [edgePrice, trace]
  | @step g q u a b hg hm ho hr ih =>
    have hq' : endState q a ≤ 10 := by
      unfold endState
      cases hz : a.flatMap digits with
      | nil => simpa using hq
      | cons f fs =>
        have hd : (f::fs).getLast (by simp) ∈ a.flatMap digits := by
          rw [hz]
          exact List.getLast_mem _
        obtain ⟨n,_,hn⟩ := List.mem_flatMap.mp hd
        have hb : (f::fs).getLast (by simp) < 10 := by
          unfold digits at hn
          split at hn
          · simp at hn
            omega
          · exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp hn)
        simpa [List.getLastD] using hb.le.trans (by decide : 10 ≤ 10)
    have h1 := hstep g hg q hq a hm ho
    have h2 := ih hq'
    rw [List.sum_append, Nat.cast_add, mul_add, price_join]
    linarith

end BaileyCert
end OMA.S_oeis_a102167

namespace OMA.S_oeis_a102167.BaileyCert
private def price0 : ℕ := 0x958d91b03808191e9f334c6d9102325a4b41672cc5529f4dc2585608c87f2f45e4bc174e833709614f2159b431985f09e06a0cdc234518760640a210dbdf81a803227db3d19f1ae27c458775a6934de599c94574a48e71ca39894ac2406804ffa32340678e01c136f5752d2584886407f0ea21851ed15391e4919101b42204388610a24c57482114488
private def price1 : ℕ := 0x880bbd682cc5eae71c33ee8409b256589b0b606bed79904fbab6a5195885ed059cb3162e773eeb109b24d2173a97daf95ee9dcfbac41b88c86acc612ebe57ba413eea146520e1902f4428835a6970f725842e85c9a13b24e49484289490918e79e12c257cae97f30c4612422b13a5684fc7e0f82e4720f421a7f8382cb52f9eb672cc5949dd55ac4584
private def price2 : ℕ := 0xa3317e1d45681b22e80cfc63526db4d7cb435cecd595b252e5e82b56807eee0592b716d29746c7e2d91b52253bd89afe53da6b1c9e8e0e55e7e8b6124acf4ea44bf26928d1969fb29080cdd53f91ef3191b9e49c7e8d319b4868e6803b963479d599f9480939702d460f3617aabe6e4ae149aaf666d55ad37b976a5df7ce69093766ccd59a2f49e8cc5
private def price (s e : ℕ) : ℤ :=
  min 774 (((((if s=0 then price0 else if s=1 then price1 else price2) >>> (11*e)) % 2048:ℕ):ℤ)-800)
private def grid0 : ℕ := 0x271001e0401e0401e0401e0401e0401e0401e0401e0401e0401e040271001e0401e0401e0401e0401e0401e0d01e0401e0401e0401e040271001e0401e0401e0401e0401e0401e0d01e0401e0401e0401e040271001e0401e0401e0401e0401e0401e0d01e0401e0401e0401e040271001e0401e0401e0401e0401e0401e0d01e0401e0401e0401e040271001e0401e0401e0401e0401e0401e0d01e0401e0401e0401e040271001e0401e0401e0401e0401e0401e0d01e0401e0401e0401e040271001e0401e0401e0401e0401e0401e0d01e0401e0401e0401e040271001e0401e0401e0401e0401e0401e0d01e0401e0401e0401e040271001e0401e0401e0401e0401e0401e0d01e0401e0401e0401e040271001e0401e0401e0401e0401e0401e0d01e0401e0401e0401e040271001e0401e0401e0401e0401e0401e0d01e0401e0401e0401e040271001e0401e0401e0401e0401e0401e0d01e0401e0401e0401e040271001e0401e0401e0401e0401e0401e0d01e9a01e0401e0401e040271001e0401e0401e0401e0401e0401e0d01e9a01e0401e0401e040271001e0401e0401e0401e0401e0401e0d01e9a01e0401e0401e040271001e0401e0401e0401e0401e0401e0d01e9a01e0401e0401e040271001e0401e0401e0401e0401e0401e0d01e9a01e0401e0401e040271001e0401e0401e0401e0401e0401e0d01e9a01e0401e0401e040271001e0401e0401e0401e0401e0401e0d01e9a01e0401e0401e040271001e0401e0401e0401e0401e0401e0d01e9a01e0401e0401e040271001e0401e0401e0401e0401e0401e0d01e9a01e0401e0401e040271001e0401e0401e0401e0401e0401e0d01e9a01e0401e0401e040271001e0401e0401e0401e0401e0401e0d01e9a01eac01e0401e040271001e0401e0401e0401e0401e0401e0d01e9a01f4801e0401e040271001e0401e0401e0401e0401e0401e0d01e9a01f4801e0401e040271001e0401e0401e0401e0401e0401e0d01e9a01f4801e0401e040271001e0401e0401e0401e0401e0401e0d01e9a01f4801e0401e040271001e0401e0401e0401e0401e0401e0d01e9a01f4801e0401e040271001e0401e0401e0401e0401e0401e0d01e9a01f4801e0401e040271001e0401e0401e0401e0401e0401e0d01e9a01f4801e0401e040271001e0401e0401e0401e0401e0401e0d01e9a01f4801e0401e040271001e0401e0401e0401e0401e0401e0d01e9a01f4801e0401e040271001e0401e0401e0401e0401e0401e0d01e9a01f4801e0401e040271001e0401e0401e0401e0401e0401e0d01e9a01f4801e0401e040271001e0401e0401e0401e0401e0401e0d01e9a01f4801edc01e040271001e0401e0401e0401e0401e0401e0d01e9a01f4801edc01e040271001f4801e0401e0401e0401e0401e0d01e9a0202001edc01e040271001f480208c01e0401e0401e0401e0d01ed60203201f2401e040271001f480208c0208c01e0401e0401e0d01f090203201f9f01e040271001f480208c0208c0206801e2801e0d01f0f020320201a01e040271001f480208c0208c0206801fd801e0d01f15020320206801e040271001f480208c0208c0206801fd801f3301f5a0208c0206801e040271001f480208c0208c0206801fd801f3301fde0208c0206801e040271001f480208c0208c0206801fd801f3301fde0208c0206801e040271001f480208c0208c0206801fd801f6601fde0208c0206801e040271001f480208c0208c0206801fd801f6601ff60208c0206801f9002710021d00208c0208c0208c0208c0207102122022a802164020b002710021f40247c0208c0208c0208c020710215e022f0021ac0211c0271002260024d30251b0208c0208c020710217302323022270217302710022db024f70253f025720208c02071021730234d0227e02173027100236b024f702578025c0025e402128022300234d0238f0222a027100245802530025f0025f0025ea025840224e023c8023c8023c802710024f40261402614026140260e02623026f8024fa024fa0251e02710026a4027e80280c027c4027490268f0275e0280c02560025a802710026ec0283002830027e8027e2027f102782028300280c0271002710f6950f6950f6950f6950f6950f6950f6950f6950f6950f6950
private def grid1 : ℕ := 0x271001904019040190401904019040190401904019040190401904027100190401904019040190401904019040197001904019040190402710019040190401904019040190401904019a601904019040190402710019040190401904019040190401904019a601904019040190402710019040190401904019040190401904019a601904019040190402710019040190401904019040190401904019a601904019040190402710019040190401904019040190401904019a601904019040190402710019040190401904019040190401904019a601904019040190402710019040190401904019040190401904019a601904019040190402710019040190401904019040190401904019a601904019040190402710019040190401904019040190401904019a601904019040190402710019040190401904019040190401904019a601904019040190402710019040190401904019040190401904019a60193a019040190402710019040190401904019040190401904019a60193a019040190402710019040190401904019040190401904019a60193a019040190402710019040190401904019040190401904019a60193a0190401a6c02710019040190401904019040190401904019a60193a0190401a6c02710019040190401904019040190401904019a60193a0190401a6c02710019040190401904019040190401904019a60193a0190401a6c02710019040190401904019040190401904019a60193a0190401a6c02710019040190401904019040190401904019a60193a0190401a6c02710019040190401904019040190401904019a60193a0190401a6c02710019040190401904019040190401904019a60193a0190401a6c02710019040190401904019040190401904019a60193a0190401a6c02710019040190401904019040190401904019a60193a0190401a6c02710019040190401904019040190401904019a60193a0190401ab402710019b80190401904019040190401904019a6019ca0190401ab402710019b801b2901904019040190401904019a6019ca0190401ab402710019b801b2901b5f019040190401904019a6019ca0195e01ab402710019b801b2901b5f01ab40190401904019a6019ca019dc01ab402710019b801b2901b5f01ab401ab40194c019a6019ca01a0001ab402710019b801b2901b5f01ab401ab401a90019a6019ca01a0001ab402710019b801b2901b5f01ab401ab401a9001a6c019ca01a0001ab402710019b801b2901b5f01ab401ab401a9001a6c01a3601a4801ab40271001a4801b2901b5f01ab401ab401ab401aea01a7e01a4801ab40271001a4801b9501bb001bb001b8301ad801aea01a7e01a4801c520271001c9a01bc201bc201bc201bc201bc201c6401d4501bc201eda0271001c9a01f4f01bc201bc201bc201bcb01c6401d6001bc201ee30271001cc701f8e01ff101bcb01bcb01bcb01cc701dc301c25020150271001d690201e020390209301bcb01bcb01d0f01dc301ca3020390271001dba020420205d020c9020c901c2501d0f01de701d0f0206f02710021620233602348023d8023d80240e02108021860218602444027100251c026180261802618026180264e0274a024e60251c0283402710026cc02861028a0028a002822027c8027a40276e02588028a00271002738028a0028a0028a00285802846028580282202714f66ec02710f6950f6950f6950f6950f6950f6950f6950f6950f6950f6950
private def grid2 : ℕ := 0x2710017ee017ee017ee017ee017ee017ee017ee017ee017ee017ee02710017ee017ee017ee017ee017ee017ee017ee017ee018e7017ee02710017ee01819017ee017ee017ee017ee017ee017ee019a5017ee027100181301819017ee017ee017ee017ee017ef017ee019a5017ee0271001813018c9017ee017ee017ee017ee01813017ee019a5017ee0271001813018c9018ea017ee018140180501813017ee019cd017ee0271001813018c9018ea018ca018140180501813017ee019cd018ca0271001813018c9018ea018ca018420180501813017ee019cd018ca0271001813018c9018ea018ca018420181c01813017ee019cd018ca0271001813018c9018ea018ca018420181c01813017ee019cd018ca0271001813018c9018ea018ca018420181c01813017ee019cd018ca027100185b018d401932018d5018d5018d50185b0185c019cd018d5027100185b01911019320191201957018d50185b0185c01a3a019970271001c0a019f3019ca019f4019c9019ca019c901a9e01b8301c9a0271001c4901dae019e501a0f019e5019e501a6701b2501b9c01cb50271001cfb01e8401eeb01a9f01ac501b8001b8401c4301ce001e5a027100218e022ab023350237901f3201f5b020080209b0214002256027100218f02347023f60237f023c40203b020e7021a60224b0235f02710024ae025b202602026090255d0256302298023db02476025a502710025d50268d0264202648025e0025e8025d502401025d402612027100273d027f302814027f40276c027460273d02718025d4027f4027100278b0285f02814028020276c027740273d02718f65b5f666202710f6950f6950f6950f6950f6950f6950f6950f6950f6950f6950
private def grid3 : ℕ := 0x2710017cd017cd017cd017cd017cd017cd017cd017cd017cd017cd02710017cd017cd017cd017cd017cd017cd017cd017cd018c6017cd02710017cd017f8017cd017cd017cd017cd017cd017cd01984017cd02710017f2017f8017cd017cd017cd017cd017ce017cd01984017cd02710017f2018a8017cd017cd017cd017cd017f2017cd01984017cd02710017f2018a8018c9017cd017f3017e4017f2017cd019ac017cd02710017f2018a8018c9018a9017f3017e4017f2017cd019ac018a902710017f2018a8018c9018a901821017e4017f2017cd019ac018a902710017f2018a8018c9018a901821017fb017f2017cd019ac018a902710017f2018a8018c9018a901821017fb017f2017cd019ac018a902710017f2018a8018c9018a901821017fb017f2017cd019ac018a9027100183a018b301911018b4018b4018b40183a0183b019ac018b4027100183a018f001911018f101936018b40183a0183b01a19019760271001be9019d2019a9019d3019a8019a9019a801a7d01b6201c790271001c2801d8d019c4019ee019c4019c401a4601b0401b7b01c940271001cda01e6301eca01a7e01aa401b5f01b6301c2201cbf01e39027100216d0228a023140235801f1101f3a01fe70207a0211f02235027100216e02326023d50235e023a30201a020c6021850222a0233e027100248d02591025e1025e80253c0254202277023ba024550258402710025b40266c0262102627025bf025c7025b4023e0025b3025f1027100271c027d2027f3027d30274b027250271c026f7025b3027d3027100281202862028b2028b90280d028130271cf6562f65b5f666202710f6950f6950f6950f6950f6950f6950f6950f6950f6950f6950
private def grid4 : ℕ := 0x2710017c8017c8017c8017c8017c8017c8017c8017c8017c8017c802710017c8017c8017c8017c8017c8017c8017c8017c8018c1017c802710017c8017f3017c8017c8017c8017c8017c8017c80197f017c802710017ed017f3017c8017c8017c8017c8017c9017c80197f017c802710017ed018a3017c8017c8017c8017c8017ed017c80197f017c802710017ed018a3018c4017c8017ee017df017ed017c8019a7017c802710017ed018a3018c4018a4017ee017df017ed017c8019a7018a402710017ed018a3018c4018a40181c017df017ed017c8019a7018a402710017ed018a3018c4018a40181c017f6017ed017c8019a7018a402710017ed018a3018c4018a40181c017f6017ed017c8019a7018a402710017ed018a3018c4018a40181c017f6017ed017c8019a7018a40271001835018ae0190c018af018af018af0183501836019a7018af0271001835018eb0190c018ec01931018af018350183601a14019710271001be4019cd019a4019ce019a3019a4019a301a7801b5d01c740271001c2301d88019bf019e9019bf019bf01a4101aff01b7601c8f0271001cd501e5e01ec501a7901a9f01b5a01b5e01c1d01cba01e340271002168022850230f0235301f0c01f3501fe2020750211a02230027100216902321023d0023590239e02015020c102180022250233902710024880258c025dc025e3025370253d02272023b5024500257f02710025af026670261c02622025ba025c2025af023db025ae025ec0271002717027cd027ee027ce027460272002717026f2025ae027ce02710027370286502914028550289a02720f64bdf6562f65b5f666202710f6950f6950f6950f6950f6950f6950f6950f6950f6950f6950
private def grid5 : ℕ := 0x2710017a6017a6017a6017a6017a6017a6017a6017a6017a6017a602710017a6017a6017a6017a6017a6017a6017a6017a60189f017a602710017a6017d1017a6017a6017a6017a6017a6017a60195d017a602710017cb017d1017a6017a6017a6017a6017a7017a60195d017a602710017cb01881017a6017a6017a6017a6017cb017a60195d017a602710017cb01881018a2017a6017cc017bd017cb017a601985017a602710017cb01881018a201882017cc017bd017cb017a6019850188202710017cb01881018a201882017fa017bd017cb017a6019850188202710017cb01881018a201882017fa017d4017cb017a6019850188202710017cb01881018a201882017fa017d4017cb017a6019850188202710017cb01881018a201882017fa017d4017cb017a6019850188202710018130188c018ea0188d0188d0188d0181301814019850188d0271001813018c9018ea018ca0190f0188d0181301814019f20194f0271001bc2019ab01982019ac01981019820198101a5601b3b01c520271001c0101d660199d019c70199d0199d01a1f01add01b5401c6d0271001cb301e3c01ea301a5701a7d01b3801b3c01bfb01c9801e12027100214602263022ed0233101eea01f1301fc002053020f80220e0271002147022ff023ae023370237c01ff30209f0215e022030231702710024660256a025ba025c1025150251b02250023930242e0255d027100258d02645025fa0260002598025a00258d023b90258c025ca02710026f5027ab027cc027ac02724026fe026f5026d00258c027ac02710027b90286a028f40293802724f64bdf64bdf6562f65b5f666202710f6950f6950f6950f6950f6950f6950f6950f6950f6950f6950
private def grid6 : ℕ := 0x2710017220172201722017220172201722017220172201722017220271001722017220172201722017220172201722017220181b0172202710017220174d017220172201722017220172201722018d90172202710017470174d017220172201722017220172301722018d9017220271001747017fd017220172201722017220174701722018d9017220271001747017fd0181e017220174801739017470172201901017220271001747017fd0181e017fe0174801739017470172201901017fe0271001747017fd0181e017fe0177601739017470172201901017fe0271001747017fd0181e017fe0177601750017470172201901017fe0271001747017fd0181e017fe0177601750017470172201901017fe0271001747017fd0181e017fe0177601750017470172201901017fe027100178f01808018660180901809018090178f017900190101809027100178f0184501866018460188b018090178f017900196e018cb0271001b3e01927018fe01928018fd018fe018fd019d201ab701bce0271001b7d01ce2019190194301919019190199b01a5901ad001be90271001c2f01db801e1f019d3019f901ab401ab801b7701c1401d8e02710020c2021df02269022ad01e6601e8f01f3c01fcf020740218a02710020c30227b0232a022b3022f801f6f0201b020da0217f0229302710023e2024e6025360253d0249102497021cc0230f023aa024d90271002509025c1025760257c025140251c025090233502508025460271002671027270274802728026a00267a026710264c02508027280271002702028430288602728f64bdf64bdf64bdf6562f65b5f666202710f6950f6950f6950f6950f6950f6950f6950f6950f6950f6950
private def grid7 : ℕ := 0x271001706017060170601706017060170601706017060170601706027100170601706017060170601706017060170601706017ff01706027100170601731017060170601706017060170601706018bd01706027100172b01731017060170601706017060170701706018bd01706027100172b017e1017060170601706017060172b01706018bd01706027100172b017e101802017060172c0171d0172b01706018e501706027100172b017e101802017e20172c0171d0172b01706018e5017e2027100172b017e101802017e20175a0171d0172b01706018e5017e2027100172b017e101802017e20175a017340172b01706018e5017e2027100172b017e101802017e20175a017340172b01706018e5017e2027100172b017e101802017e20175a017340172b01706018e5017e20271001773017ec0184a017ed017ed017ed0177301774018e5017ed0271001773018290184a0182a0186f017ed017730177401952018af0271001b220190b018e20190c018e1018e2018e1019b601a9b01bb20271001b6101cc6018fd01927018fd018fd0197f01a3d01ab401bcd0271001c1301d9c01e03019b7019dd01a9801a9c01b5b01bf801d7202710020a6021c30224d0229101e4a01e7301f2001fb3020580216e02710020a70225f0230e02297022dc01f5301fff020be021630227702710023c6024ca0251a02521024750247b021b0022f30238e024bd02710024ed025a50255a02560024f802500024ed02319024ec0252a02710026550270b0272c0270c026840265e0265502630024ec0270c0271002730028710272cf64bdf64bdf64bdf64bdf6562f65b5f666202710f6950f6950f6950f6950f6950f6950f6950f6950f6950f6950
private def grid8 : ℕ := 0x27100172b0172b0172b0172b0172b0172b0172b0172b0172b0172b027100172b0172b0172b0172b0172b0172b0172b0172b018240172b027100172b017560172b0172b0172b0172b0172b0172b018e20172b0271001750017560172b0172b0172b0172b0172c0172b018e20172b0271001750018060172b0172b0172b0172b017500172b018e20172b027100175001806018270172b0175101742017500172b0190a0172b02710017500180601827018070175101742017500172b0190a0180702710017500180601827018070177f01742017500172b0190a0180702710017500180601827018070177f01759017500172b0190a0180702710017500180601827018070177f01759017500172b0190a0180702710017500180601827018070177f01759017500172b0190a018070271001798018110186f01812018120181201798017990190a0181202710017980184e0186f0184f0189401812017980179901977018d40271001b47019300190701931019060190701906019db01ac001bd70271001b8601ceb019220194c0192201922019a401a6201ad901bf20271001c3801dc101e28019dc01a0201abd01ac101b8001c1d01d9702710020cb021e802272022b601e6f01e9801f4501fd80207d0219302710020cc0228402333022bc0230101f7802024020e3021880229c02710023eb024ef0253f025460249a024a0021d502318023b3024e20271002512025ca0257f025850251d02525025120233e025110254f027100267a027300275102731026a9026830267a026550251102731027100270b02730f651af64bdf64bdf64bdf64bdf6562f65b5f666202710f6950f6950f6950f6950f6950f6950f6950f6950f6950f6950
private def grid9 : ℕ := 0x2710017e5017e5017e5017e5017e5017e5017e5017e5017e5017e502710017e5017e5017e5017e5017e5017e5017e5017e5018de017e502710017e501810017e5017e5017e5017e5017e5017e50199c017e5027100180a01810017e5017e5017e5017e5017e6017e50199c017e5027100180a018c0017e5017e5017e5017e50180a017e50199c017e5027100180a018c0018e1017e50180b017fc0180a017e5019c4017e5027100180a018c0018e1018c10180b017fc0180a017e5019c4018c1027100180a018c0018e1018c101839017fc0180a017e5019c4018c1027100180a018c0018e1018c101839018130180a017e5019c4018c1027100180a018c0018e1018c101839018130180a017e5019c4018c1027100180a018c0018e1018c101839018130180a017e5019c4018c10271001852018cb01929018cc018cc018cc0185201853019c4018cc02710018520190801929019090194e018cc018520185301a310198e0271001c01019ea019c1019eb019c0019c1019c001a9501b7a01c910271001c4001da5019dc01a06019dc019dc01a5e01b1c01b9301cac0271001cf201e7b01ee201a9601abc01b7701b7b01c3a01cd701e510271002185022a20232c0237001f2901f5201fff02092021370224d02710021860233e023ed02376023bb02032020de0219d022420235602710024a5025a9025f902600025540255a0228f023d20246d0259c02710025cc02684026390263f025d7025df025cc023f8025cb026090271002734027ea0280b027eb027630273d027340270f025cb027eb0271002734f64bcf651af64bdf64bdf64bdf64bdf6562f65b5f666202710f6950f6950f6950f6950f6950f6950f6950f6950f6950f6950
private def table (s : ℕ) : ℕ × ℕ := match s with
  | 0 => (grid0,56)
  | 1 => (grid1,45)
  | 2 => (grid2,22)
  | 3 => (grid3,22)
  | 4 => (grid4,22)
  | 5 => (grid5,22)
  | 6 => (grid6,22)
  | 7 => (grid7,22)
  | 8 => (grid8,22)
  | _ => (grid9,22)
private def pot (s g q : ℕ) : ℤ :=
  ((((table s).1 >>> (20*(11*min g (table s).2+q))) % 1048576:ℕ):ℤ)-10000
end OMA.S_oeis_a102167.BaileyCert

namespace OMA.S_oeis_a102167.BaileyCert

def lowRhs (p : ℕ → ℤ) (g q t : ℕ) : ℤ :=
  4*((10*g+t:ℕ):ℤ) - p (10*g+t) - (if q < 10 then p (10*q+g) else 0) +
  ((List.range t).map fun x => if x=g ∨ x=q then 0 else
    min 0 (4*((10*g+x:ℕ):ℤ) - p (10*g+x) - p (10*x+g))).sum

def lowTest (p : ℕ → ℤ) (H : ℕ → ℕ → ℤ) (s g q : ℕ) : Prop :=
  H (g+1) q ≤ H g q ∧ ∀ t < 10, (q=10 → g=s) → ¬(q=g ∧ t=g) →
    H (g+1) t ≤ H g q + lowRhs p g q t

end OMA.S_oeis_a102167.BaileyCert

namespace OMA.S_oeis_a102167.BaileyCert

private lemma lo_digits (g x : ℕ) (hg : 0 < g) (hg' : g < 10) (hx : x < 10) :
    digits (10*g+x) = [g,x] := by
  have h : ∀ i j : Fin 10, i.val = 0 ∨ digits (10*i.val+j.val) = [i.val,j.val] := by
    decide +kernel
  exact (h ⟨g,hg'⟩ ⟨x,hx⟩).resolve_left (Nat.ne_of_gt hg)

private def loEdges (g : ℕ) (l : List ℕ) :=
  l.flatMap fun x => [10*g+x,10*x+g]

private lemma lo_trace (g t : ℕ) (hg : 0<g) (hg' : g<10) (ht : t<10) (q : ℕ) (l : List ℕ)
    (hb : ∀x∈l, x<10) :
    trace q (((l++[t]).map (10*g+·)).flatMap digits) =
      (if q<10 then [10*q+g] else []) ++ loEdges g l ++ [10*g+t] := by
  induction l generalizing q with
  | nil => by_cases hq : q<10 <;> simp [lo_digits g t hg hg' ht,trace,hq,hg',loEdges]
  | cons x l ih =>
    have hx := hb x (by simp)
    have hi := ih x (fun z hz => hb z (by simp [hz]))
    simp only [List.cons_append,List.map_cons,List.flatMap_cons,lo_digits g x hg hg' hx,
      List.cons_append,List.nil_append,trace,if_pos hg']
    rw [hi,if_pos hx]
    by_cases hq : q<10 <;> simp [hq,loEdges]

private lemma lo_qmem {g x : ℕ} {l : List ℕ} (hx : x∈l) : 10*x+g ∈ loEdges g l :=
  List.mem_flatMap.mpr ⟨x,hx,by simp⟩

private lemma lo_no_self (g : ℕ) (l : List ℕ) (h : (loEdges g l).Nodup) : g ∉ l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    change ((10*g+x) :: (10*x+g) :: loEdges g l).Nodup at h
    have h' := List.nodup_cons.mp h
    have hx : g≠x := by rintro rfl; exact h'.1 (by simp)
    simpa [hx] using ih (List.nodup_cons.mp h'.2).2

private lemma lo_subset_sum (u v : ℕ → ℤ) {l r : List ℕ} (sub : l.Sublist r)
    (hv : ∀x, v x ≤ 0) (hu : ∀x∈l, v x ≤ u x) :
    (r.map v).sum ≤ (l.map u).sum := by
  induction sub with
  | slnil => simp
  | cons x _ ih =>
    have := ih hu
    simp only [List.map_cons,List.sum_cons]
    linarith [hv x]
  | cons_cons x _ ih =>
    have h1 := hu x (by simp)
    have h2 := ih (fun z hz => hu z (by simp [hz]))
    simp only [List.map_cons,List.sum_cons]
    linarith

private def loNet (p : ℕ → ℤ) (g x : ℕ) :=
  4*((10*g+x:ℕ):ℤ)-p (10*g+x)-p (10*x+g)

private lemma lo_net_sum (p : ℕ → ℤ) (g : ℕ) (l : List ℕ) :
    (l.map (loNet p g)).sum =
    4*(((l.map (10*g+·)).sum : ℕ):ℤ) - ((loEdges g l).map p).sum := by
  induction l with
  | nil => simp [loEdges]
  | cons x l ih =>
    change _ = _ - (((10*g+x) :: (10*x+g) :: loEdges g l).map p).sum
    simp only [List.map_cons,List.sum_cons,Nat.cast_add] at *
    unfold loNet at *
    simp only [Nat.cast_add] at ih ⊢
    linarith only [ih]

private theorem low_step (p : ℕ → ℤ) (H : ℕ → ℕ → ℤ) (s g q : ℕ)
    (hg : 0 < g) (hg' : g < 10) (hq : q ≤ 10) (h : lowTest p H s g q)
    {ns : List ℕ} (hn : ns ∈ options g) (ha : allowed s q ns) :
    H (g+1) (endState q ns) ≤ H g q + 4*(ns.sum:ℤ) - edgePrice p q ns := by
  have hs : ns.Sublist ((List.range 10).map (10*g+·)) := by
    simpa [options,hg',block,show g<100 by omega,List.mem_sublists] using hn
  obtain ⟨ds,hds,rfl⟩ := List.sublist_map_iff.mp hs
  rcases List.eq_nil_or_concat ds with rfl | ⟨l,t,he⟩
  · simpa [endState,edgePrice,trace] using h.1
  rw [List.concat_eq_append] at he
  subst ds
  have ht : t<10 := List.mem_range.mp (hds.subset (by simp))
  have hb : ∀x∈l, x<10 := fun x hx => List.mem_range.mp (hds.subset (by simp [hx]))
  have hpair := List.pairwise_append.mp (List.pairwise_lt_range.sublist hds)
  have hlt : ∀x∈l, x<t := fun x hx => hpair.2.2 x hx t (by simp)
  have hsub : l.Sublist (List.range t) := by
    apply List.sublist_of_subperm_of_pairwise _ (hpair.1.imp Nat.le_of_lt) List.pairwise_le_range
    exact (show l.Nodup from hpair.1.imp Nat.ne_of_lt).subperm (fun {x} hx => List.mem_range.mpr (hlt x hx))
  have tr := lo_trace g t hg hg' ht q l hb
  have hd := ha.2
  rw [tr] at hd
  have mid := (List.nodup_append.mp (List.nodup_append.mp hd).1).2.1
  have hng := lo_no_self g l mid
  have hnq : q ∉ l := by
    intro hm
    have hsmall := hb q hm
    have hd' := (List.nodup_append.mp (List.nodup_append.mp hd).1).2.2
    exact hd' _ (by simp [hsmall]) _ (lo_qmem hm) rfl
  have hlast : ¬(q=g ∧ t=g) := by
    rintro ⟨rfl,rfl⟩
    exact (List.nodup_append.mp hd).2.2 (10*t+t) (by simp [hg']) (10*t+t) (by simp) rfl
  have hfirst : q=10 → g=s := by
    intro he
    have hh := ha.1 he (by simp)
    cases l with
    | nil => simpa [lo_digits g t hg hg' ht] using hh
    | cons x l => simpa [lo_digits g x hg hg' (hb x (by simp))] using hh
  have hh := h.2 t ht hfirst hlast
  have hend : endState q (((l++[t]).map (10*g+·))) = t := by
    simp [endState,List.map_append,List.flatMap_append,lo_digits g t hg hg' ht]
  rw [hend]
  let v := fun x => if x=g ∨ x=q then (0:ℤ) else min 0 (loNet p g x)
  have hV : ∀x, v x≤0 := by intro x; dsimp [v]; split <;> simp
  have hm := lo_subset_sum (loNet p g) v hsub hV (by
    intro x hx
    have h1 : x≠g := by rintro rfl; exact hng hx
    have h2 : x≠q := by rintro rfl; exact hnq hx
    simp [v,h1,h2])
  rw [lo_net_sum] at hm
  unfold edgePrice
  rw [tr]
  unfold lowRhs at hh
  change _ ≤ _ + (_ - _ - _ + ((List.range t).map v).sum) at hh
  simp only [List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,Nat.cast_add]
  by_cases hq' : q<10 <;> simp only [hq',if_true,if_false,List.map_singleton,List.sum_singleton,List.map_nil,List.sum_nil] at hh ⊢ <;> push_cast at hh ⊢ hm <;> linarith only [hh,hm]

end OMA.S_oeis_a102167.BaileyCert

namespace OMA.S_oeis_a102167.BaileyCert
private theorem digits_low {n : ℕ} (hn : n < 10) : digits n=[n] := by
  interval_cases n <;> decide

private theorem singles_tail (p K : ℕ → ℤ)
    (hup : ∀ a < 10, ∀ b < 10, a < b → K b ≤ K a + 4*(b:ℤ) - p (10*a+b))
    (a : ℕ) (xs : List ℕ) (ha : a<10) (hb : ∀ x∈xs,x<10)
    (ho : (a::xs).Pairwise (· < ·)) :
    K (xs.getLastD a) ≤ K a + 4*(xs.sum:ℤ) - ((trace a xs).map p).sum := by
  induction xs generalizing a with
  | nil => simp [trace]
  | cons b bs ih =>
    obtain ⟨hab,ho'⟩ := List.pairwise_cons.mp ho
    have h1 := hup a ha b (hb b (by simp)) (hab b (by simp))
    have h2 := ih b (hb b (by simp)) (fun z hz => hb z (by simp [hz])) (by
      exact List.pairwise_cons.mpr ⟨(List.pairwise_cons.mp ho').1, (List.pairwise_cons.mp ho').2⟩)
    have he : (b::bs).getLastD a = bs.getLastD b := by cases bs <;> rfl
    rw [he]
    simp only [trace, if_pos ha, List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
    omega

private def startTest (s : ℕ) : Prop :=
  (∀ q : Fin 11, pot s 1 q ≤ pot s 0 q) ∧
  (∀ (q : Fin 11) (a : Fin 10), (q.val=10 → a.val=s) →
    pot s 1 a ≤ pot s 0 q + 4*(a.val:ℤ) - (if q.val<10 then price s (10*q.val+a.val) else 0)) ∧
  ∀ a b : Fin 10, a.val<b.val → pot s 1 b ≤ pot s 1 a + 4*(b.val:ℤ) - price s (10*a.val+b.val)

private theorem start_step (s q : ℕ) (hq : q≤10) (test : startTest s)
    {ns : List ℕ} (hn : ns∈options 0) (ha : allowed s q ns) :
    pot s 1 (endState q ns) ≤ pot s 0 q + 4*(ns.sum:ℤ) - edgePrice (price s) q ns := by
  have sub : ns.Sublist (List.range 10) := by simpa [options, block] using hn
  have bound (d : ℕ) (hd : d∈ns) : d<10 := List.mem_range.mp (sub.subset hd)
  have flat : ns.flatMap digits = ns := by
    have help (xs : List ℕ) (ha : ∀d∈xs,d<10) : xs.flatMap digits = xs := by
      induction xs with
      | nil => rfl
      | cons a bs ih =>
        simp [List.flatMap_cons, digits_low (ha a (by simp)), ih (fun x hx => ha x (by simp [hx]))]
    exact help ns bound
  simp only [edgePrice, endState, flat]
  rcases test with ⟨sk,first,up⟩
  cases ns with
  | nil => simpa [trace] using sk ⟨q,by omega⟩
  | cons a bs =>
    have a10 := bound a (by simp)
    have hstart : q=10 → a=s := by
      intro eq
      simpa [flat] using ha.1 eq (by simp)
    have h1 := first ⟨q,by omega⟩ ⟨a,a10⟩ hstart
    have h2 := singles_tail (price s) (pot s 1)
      (fun x hx y hy hxy => up ⟨x,hx⟩ ⟨y,hy⟩ hxy) a bs a10
      (fun x hx => bound x (by simp [hx])) (List.pairwise_lt_range.sublist sub)
    have he : (a::bs).getLastD q = bs.getLastD a := by cases bs <;> rfl
    rw [he]
    by_cases h : q<10 <;> simp only [trace, h, if_true, if_false, List.map_cons, List.sum_cons, Nat.cast_add, mul_add, sub_zero] at h1 ⊢ <;> omega
end OMA.S_oeis_a102167.BaileyCert

namespace OMA.S_oeis_a102167.BaileyCert

private def verifyOne (s g q : ℕ) (ns : List ℕ) : Bool :=
  let ds := ns.flatMap digits
  let es := trace q ds
  (q == 10 && !ns.isEmpty && ds.headD 10 != s) ||
    !decide es.Nodup ||
    decide (pot s (g+1) (ds.getLastD q) ≤ pot s g q + 4*(ns.sum:ℤ) -
      (es.map (price s)).sum)

private def verifyGroup (s g : ℕ) : Bool :=
  (options g).all fun ns => (List.range 11).all fun q => verifyOne s g q ns

private theorem verified_step {s g q : ℕ} {ns : List ℕ}
    (v : verifyGroup s g = true) (hq : q ≤ 10) (hn : ns ∈ options g)
    (ha : allowed s q ns) :
    pot s (g+1) (endState q ns) ≤ pot s g q + 4*(ns.sum:ℤ) -
      edgePrice (price s) q ns := by
  have z := List.all_eq_true.mp (List.all_eq_true.mp v ns hn) q (List.mem_range.mpr (by omega))
  unfold verifyOne at z
  rcases ha with ⟨start, nodup⟩
  have bad : (q == 10 && !ns.isEmpty && (ns.flatMap digits).headD 10 != s) = false := by
    by_cases h : q=10
    · by_cases nn : ns = []
      · simp [nn]
      · rw [start h nn]
        simp
    · simp [h]
  simp only [bad, decide_eq_true nodup, Bool.not_true, Bool.false_or, decide_eq_true_eq] at z
  exact z

end OMA.S_oeis_a102167.BaileyCert

namespace OMA.S_oeis_a102167.BaileyCert

private theorem trace_le (q : ℕ) (ds : List ℕ) : (trace q ds).length ≤ ds.length := by
  induction ds generalizing q with
  | nil => simp [trace]
  | cons a ds ih => simp only [trace]; split <;> simp <;> have hh := ih a <;> omega

private theorem price_cap (s : ℕ) (es : List ℕ) :
    (es.map (price s)).sum ≤ 774*(es.length:ℤ) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have v : price s e ≤ 774 := min_le_left .. 
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    omega

private theorem settled (s : ℕ) (hs : s<10) (g : ℕ) (hg : 60 ≤ g) (q : ℕ) :
    pot s g q = pot s 60 q := by
  have cap : (table s).2 ≤ 60 := by interval_cases s <;> decide
  simp only [pot, min_eq_right (cap.trans hg), min_eq_right cap]

private theorem high_step (s g q : ℕ) (hs : s<10) (hg : 60≤g) (hg' : g<120) (hq : q≤10)
    (cap : ∀ (i : Fin 10) (a : Fin 10) (b : Fin 11), pot i 60 a ≤ pot i 60 b)
    {ns : List ℕ} (hn : ns ∈ options g) :
    pot s (g+1) (endState q ns) ≤ pot s g q + 4*(ns.sum:ℤ) - edgePrice (price s) q ns := by
  rw [settled s hs (g+1) (by omega), settled s hs g hg]
  have hh : ¬g<10 := by omega
  simp only [options, if_neg hh, List.mem_cons, List.mem_map] at hn
  rcases hn with rfl | ⟨n,hn,rfl⟩
  · simp [endState, edgePrice, trace]
  have lo : 600≤n ∧ n<3000 := by
    simp only [block] at hn
    split at hn <;> obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn <;> have := List.mem_range.mp hi <;> omega
  have hlen : 774*((digits n).length:ℤ) ≤ 4*(n:ℤ) := by
    by_cases h : n<1000
    · have z := (Nat.digits_length_le_iff (by decide : 1<10) n (k:=3)).mpr (by simpa using h)
      simp [digits, show n≠0 by omega] 
      omega
    · have z := (Nat.digits_length_le_iff (by decide : 1<10) n (k:=4)).mpr (by omega)
      simp [digits, show n≠0 by omega]
      omega
  have hpr := price_cap s (trace q (digits n))
  have htr := trace_le q (digits n)
  have hnon : digits n ≠ [] := br_digits_ne n
  have endb : (digits n).getLastD q < 10 := by
    cases e : digits n with
    | nil => contradiction
    | cons a as =>
      have z : (a::as).getLast (by simp) ∈ digits n := by rw [e]; exact List.getLast_mem _
      simpa [List.getLastD] using br_digit_bound n _ z
  have cc := cap ⟨s,hs⟩ ⟨_,endb⟩ ⟨q,by omega⟩
  simp only [endState, List.flatMap_cons, List.flatMap_nil, List.append_nil, edgePrice,
    List.sum_cons, List.sum_nil, add_zero] at cc ⊢
  omega
end OMA.S_oeis_a102167.BaileyCert

namespace OMA.S_oeis_a102167.BaileyCert

private def testLow (s g : ℕ) : Bool :=
  (List.range 11).all fun q =>
    decide (pot s (g+1) q ≤ pot s g q) &&
    (List.range 10).all fun t =>
      (q==10 && g != s || (q==g && t==g)) ||
      decide (pot s (g+1) t ≤ pot s g q + lowRhs (price s) g q t)

private theorem low_ok {s g q : ℕ} (hh : testLow s g = true) (hq : q≤10) :
    lowTest (price s) (pot s) s g q := by
  have ab := List.all_eq_true.mp hh q (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true] at ab
  rcases ab with ⟨a,b⟩
  refine ⟨of_decide_eq_true a, fun t ht hst hne => ?_⟩
  have h := List.all_eq_true.mp b t (List.mem_range.mpr ht)
  simp at h
  rcases h with (⟨h1,h2⟩ | he) | win
  · exact False.elim (h2 (hst h1))
  · exact False.elim (hne he)
  · exact win

end OMA.S_oeis_a102167.BaileyCert

namespace OMA.S_oeis_a102167.BaileyCert
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem startNums (s : Fin 10) : startTest s := by
  unfold startTest
  fin_cases s <;> decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem stableNums : ∀ (i : Fin 10) (a : Fin 10) (b : Fin 11), pot i 60 a ≤ pot i 60 b := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem lo0 : (List.range 9).all (fun j => testLow 0 (j+1)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem lo1 : (List.range 9).all (fun j => testLow 1 (j+1)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem lo2 : (List.range 9).all (fun j => testLow 2 (j+1)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem lo3 : (List.range 9).all (fun j => testLow 3 (j+1)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem lo4 : (List.range 9).all (fun j => testLow 4 (j+1)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem lo5 : (List.range 9).all (fun j => testLow 5 (j+1)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem lo6 : (List.range 9).all (fun j => testLow 6 (j+1)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem lo7 : (List.range 9).all (fun j => testLow 7 (j+1)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem lo8 : (List.range 9).all (fun j => testLow 8 (j+1)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem lo9 : (List.range 9).all (fun j => testLow 9 (j+1)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem lowNums (s : ℕ) (hs : s<10) (g : ℕ) (hg : 0<g) (h : g<10) : testLow s g = true := by
  have r : (List.range 9).all (fun j => testLow s (j+1)) = true := by
    interval_cases s
    · exact lo0
    · exact lo1
    · exact lo2
    · exact lo3
    · exact lo4
    · exact lo5
    · exact lo6
    · exact lo7
    · exact lo8
    · exact lo9
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g≠0)
  exact List.all_eq_true.mp r j (List.mem_range.mpr (by omega))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi0_0 : (List.range 10).all (fun j => verifyGroup 0 (10+10*0+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi0_1 : (List.range 10).all (fun j => verifyGroup 0 (10+10*1+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi0_2 : (List.range 10).all (fun j => verifyGroup 0 (10+10*2+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi0_3 : (List.range 10).all (fun j => verifyGroup 0 (10+10*3+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi0_4 : (List.range 10).all (fun j => verifyGroup 0 (10+10*4+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi1_0 : (List.range 10).all (fun j => verifyGroup 1 (10+10*0+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi1_1 : (List.range 10).all (fun j => verifyGroup 1 (10+10*1+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi1_2 : (List.range 10).all (fun j => verifyGroup 1 (10+10*2+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi1_3 : (List.range 10).all (fun j => verifyGroup 1 (10+10*3+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi1_4 : (List.range 10).all (fun j => verifyGroup 1 (10+10*4+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi2_0 : (List.range 10).all (fun j => verifyGroup 2 (10+10*0+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi2_1 : (List.range 10).all (fun j => verifyGroup 2 (10+10*1+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi2_2 : (List.range 10).all (fun j => verifyGroup 2 (10+10*2+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi2_3 : (List.range 10).all (fun j => verifyGroup 2 (10+10*3+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi2_4 : (List.range 10).all (fun j => verifyGroup 2 (10+10*4+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi3_0 : (List.range 10).all (fun j => verifyGroup 3 (10+10*0+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi3_1 : (List.range 10).all (fun j => verifyGroup 3 (10+10*1+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi3_2 : (List.range 10).all (fun j => verifyGroup 3 (10+10*2+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi3_3 : (List.range 10).all (fun j => verifyGroup 3 (10+10*3+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi3_4 : (List.range 10).all (fun j => verifyGroup 3 (10+10*4+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi4_0 : (List.range 10).all (fun j => verifyGroup 4 (10+10*0+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi4_1 : (List.range 10).all (fun j => verifyGroup 4 (10+10*1+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi4_2 : (List.range 10).all (fun j => verifyGroup 4 (10+10*2+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi4_3 : (List.range 10).all (fun j => verifyGroup 4 (10+10*3+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi4_4 : (List.range 10).all (fun j => verifyGroup 4 (10+10*4+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi5_0 : (List.range 10).all (fun j => verifyGroup 5 (10+10*0+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi5_1 : (List.range 10).all (fun j => verifyGroup 5 (10+10*1+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi5_2 : (List.range 10).all (fun j => verifyGroup 5 (10+10*2+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi5_3 : (List.range 10).all (fun j => verifyGroup 5 (10+10*3+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi5_4 : (List.range 10).all (fun j => verifyGroup 5 (10+10*4+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi6_0 : (List.range 10).all (fun j => verifyGroup 6 (10+10*0+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi6_1 : (List.range 10).all (fun j => verifyGroup 6 (10+10*1+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi6_2 : (List.range 10).all (fun j => verifyGroup 6 (10+10*2+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi6_3 : (List.range 10).all (fun j => verifyGroup 6 (10+10*3+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi6_4 : (List.range 10).all (fun j => verifyGroup 6 (10+10*4+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi7_0 : (List.range 10).all (fun j => verifyGroup 7 (10+10*0+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi7_1 : (List.range 10).all (fun j => verifyGroup 7 (10+10*1+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi7_2 : (List.range 10).all (fun j => verifyGroup 7 (10+10*2+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi7_3 : (List.range 10).all (fun j => verifyGroup 7 (10+10*3+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi7_4 : (List.range 10).all (fun j => verifyGroup 7 (10+10*4+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi8_0 : (List.range 10).all (fun j => verifyGroup 8 (10+10*0+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi8_1 : (List.range 10).all (fun j => verifyGroup 8 (10+10*1+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi8_2 : (List.range 10).all (fun j => verifyGroup 8 (10+10*2+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi8_3 : (List.range 10).all (fun j => verifyGroup 8 (10+10*3+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi8_4 : (List.range 10).all (fun j => verifyGroup 8 (10+10*4+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi9_0 : (List.range 10).all (fun j => verifyGroup 9 (10+10*0+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi9_1 : (List.range 10).all (fun j => verifyGroup 9 (10+10*1+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi9_2 : (List.range 10).all (fun j => verifyGroup 9 (10+10*2+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi9_3 : (List.range 10).all (fun j => verifyGroup 9 (10+10*3+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem mi9_4 : (List.range 10).all (fun j => verifyGroup 9 (10+10*4+j)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem midNums (s : ℕ) (hs : s<10) (g : ℕ) (a : 10≤g) (b : g<60) : verifyGroup s g = true := by
  let k := (g-10)/10
  have hk : k < 5 := by dsimp [k]; omega
  have r : (List.range 10).all (fun j => verifyGroup s (10+10*k+j)) = true := by
    interval_cases s <;> interval_cases k
    · exact mi0_0
    · exact mi0_1
    · exact mi0_2
    · exact mi0_3
    · exact mi0_4
    · exact mi1_0
    · exact mi1_1
    · exact mi1_2
    · exact mi1_3
    · exact mi1_4
    · exact mi2_0
    · exact mi2_1
    · exact mi2_2
    · exact mi2_3
    · exact mi2_4
    · exact mi3_0
    · exact mi3_1
    · exact mi3_2
    · exact mi3_3
    · exact mi3_4
    · exact mi4_0
    · exact mi4_1
    · exact mi4_2
    · exact mi4_3
    · exact mi4_4
    · exact mi5_0
    · exact mi5_1
    · exact mi5_2
    · exact mi5_3
    · exact mi5_4
    · exact mi6_0
    · exact mi6_1
    · exact mi6_2
    · exact mi6_3
    · exact mi6_4
    · exact mi7_0
    · exact mi7_1
    · exact mi7_2
    · exact mi7_3
    · exact mi7_4
    · exact mi8_0
    · exact mi8_1
    · exact mi8_2
    · exact mi8_3
    · exact mi8_4
    · exact mi9_0
    · exact mi9_1
    · exact mi9_2
    · exact mi9_3
    · exact mi9_4
  have e : 10+10*k+(g-10)%10 = g := by dsimp [k]; omega
  exact e ▸ List.all_eq_true.mp r ((g-10)%10) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem objectiveNums : ∀ i : Fin 10, (4:ℤ)*2994 < pot i 120 i - pot i 0 10 + ((List.range 100).map (price i)).sum := by decide +kernel
end OMA.S_oeis_a102167.BaileyCert

namespace OMA.S_oeis_a102167.BaileyCert

private theorem optimal (xs : List ℕ) (hx : Valid xs) : 2995 ≤ xs.sum := by
  by_contra! short
  have hw : xs.sum ≤ 2994 := by omega
  obtain ⟨s,hs,rt⟩ := route_of_valid xs hx hw
  have steps (g : ℕ) (hg : g<120) (q : ℕ) (hq : q≤10) (ns : List ℕ)
      (hn : ns∈options g) (ha : allowed s q ns) :
      pot s (g+1) (endState q ns) ≤ pot s g q + 4*(ns.sum:ℤ) - edgePrice (price s) q ns := by
    rcases Nat.eq_zero_or_pos g with rfl|pos
    · exact start_step s q hq (startNums ⟨s,hs⟩) hn ha
    by_cases sm : g<10
    · exact low_step (price s) (pot s) s g q pos sm hq (low_ok (lowNums s hs g pos sm) hq) hn ha
    by_cases mid : g<60
    · exact verified_step (midNums s hs g (by omega) mid) hq hn ha
    · exact high_step s g q hs (by omega) hg hq stableNums hn
  have z := telescoping (price s) 4 (pot s) s steps rt (by decide)
  have exactPrice : edgePrice (price s) 10 xs = ((List.range 100).map (price s)).sum :=
    (hx.2.map (price s)).sum_eq
  rw [exactPrice] at z
  have final := objectiveNums ⟨s,hs⟩
  change 4*2994 < pot s 120 s - pot s 0 10 + ((List.range 100).map (price s)).sum at final
  omega

end OMA.S_oeis_a102167.BaileyCert

open OMA.S_oeis_a102167 in
theorem OMA.solution : type_of% @OMA.S_oeis_a102167.main := by
  refine ⟨?_, ?_, BaileyCert.optimal⟩
  · unfold Valid
    decide +kernel
  · decide +kernel
