import OMAStatements.S_oeis_a401694

namespace OMA.S_oeis_a401694
inductive Path : State → ℕ → State → Prop where
  | refl (a) : Path a 0 a
  | snoc {a b c t} : Path a t b → Move b c → Path a (t+1) c

def reached (m : Mode) (N s : ℕ) (v : State) : Prop :=
  ∃ start, seed m N start ∧ Path start (N-s) v

/-- Every bucket is an ordered pair of source and destination. Hence
saturation means precisely that all source states with a legal outgoing
move are reached. Distinct move types have different strand-count changes. -/
def full (m : Mode) (N s : ℕ) : Prop :=
  ∀ v, bounded s v → (∃ w, Move v w ∧ bounded (s-1) w) → reached m N s v

end OMA.S_oeis_a401694
namespace OMA.S_oeis_a401694

theorem catPath {u v w : State} {a b : ℕ} (h : Path u a v) (j : Path v b w) : Path u (a+b) w := by
  induction j with
  | refl => simpa using h
  | snoc _ step ih => exact .snoc ih step

theorem onePath {u v : State} (h : Move u v) : Path u 1 v := .snoc (.refl u) h

theorem makeL (f l r : Forest) (s : List Frame) :
    Path ⟨l,r,s⟩ (2*f.arcs) ⟨f.cat l,r,s⟩ := by
  induction f generalizing l r s with
  | nil => exact .refl _
  | node a b ha hb =>
    have h₁ := Path.snoc (hb l r s) (Move.insert _ _ _)
    have h₂ := catPath h₁ (ha .nil .nil ((b.cat l,r)::s))
    have ht : ∀ x : Forest, x.cat .nil = x := by
      intro x
      induction x with | nil => rfl | node i j _ hj => simp [Forest.cat,hj]
    have h₃ := Path.snoc (by simpa only [ht] using h₂) (Move.downL a (b.cat l) r s)
    convert h₃ using 1 <;> simp [Forest.arcs,Forest.cat]; omega

theorem catNil (x : Forest) : x.cat .nil = x := by
  induction x with | nil => rfl | node i j _ hj => simp [Forest.cat,hj]

theorem makeR (f l r : Forest) (s : List Frame) :
    Path ⟨l,r,s⟩ (2*f.arcs) ⟨l,f.cat r,s⟩ := by
  induction f generalizing l r s with
  | nil => exact .refl _
  | node a b ha hb =>
    have h₁ := Path.snoc (hb l r s) (Move.insert _ _ _)
    have h₂ := catPath h₁ (ha .nil .nil ((l,b.cat r)::s))
    have h₃ := Path.snoc (by simpa only [catNil] using h₂) (Move.downR a l (b.cat r) s)
    convert h₃ using 1 <;> simp [Forest.arcs,Forest.cat]; omega

def weight (f : Frame) := 2*f.1.arcs+2*f.2.arcs+1
def cost (v : State) := 2*v.left.arcs+2*v.right.arcs+(v.outer.map weight).sum

theorem build (v : State) : Path (nested 0) (cost v) v := by
  obtain ⟨l,r,s⟩ := v
  induction s generalizing l r with
  | nil =>
    simpa [cost,nested,catNil] using catPath (makeL l .nil .nil []) (makeR r (l.cat .nil) .nil [])
  | cons f s ih =>
    have p := Path.snoc (ih f.1 f.2) (Move.insert _ _ _)
    have p₂ := catPath p (makeL l .nil .nil (f::s))
    have p₃ := catPath (by simpa only [catNil] using p₂) (makeR r l .nil (f::s))
    simp only [catNil] at p₃
    convert p₃ using 1; simp [cost,weight]; omega

theorem firstPath {a v : State} {t : ℕ} (h : Path a (t+1) v) :
    ∃ b, Move a b ∧ Path b t v := by
  generalize he : t+1 = k at h
  induction h generalizing t with
  | refl => omega
  | @snoc u w j h m ih =>
    cases t with
    | zero =>
      have : j=0 := by omega
      subst j
      cases h
      exact ⟨_,m,.refl _⟩
    | succ d =>
      obtain ⟨b,hab,hbw⟩ := ih (t:=d) (by omega)
      exact ⟨b,hab,.snoc hbw m⟩

theorem buildOdd {v : State} {t : ℕ} (h : cost v=t+1) : Path (nested 1) t v := by
  obtain ⟨b,m,p⟩ := firstPath (h ▸ build v)
  cases m
  exact p

theorem cost_lengths (v : State) :
    cost v + v.outer.length = above v + below v ∧ above v%2 = v.outer.length%2 := by
  obtain ⟨l,r,s⟩ := v
  simp only [cost,above,below]
  induction s with
  | nil => simp
  | cons f s ih => simp [weight] at *; omega

theorem twoMore {a b v : State} {t : ℕ} (ab : Move a b) (ba : Move b a) (p : Path a t v) :
    ∀ k, Path a (t+2*k) v := by
  intro k
  induction k with
  | zero => simpa using p
  | succ k ih =>
    have z := catPath (Path.snoc (onePath ab) ba) ih
    convert z using 1; omega

theorem allSuff (m : Mode) (n N : ℕ) (hn : 1 ≤ n) (h : 3*n+1+n%2 ≤ N) :
    ∀ v, bounded (n+1) v → reached m N (n+1) v := by
  intro v hv
  obtain ⟨ha,hb,hpa,hpb,hv0⟩ := hv
  obtain ⟨hc,hp⟩ := cost_lengths v
  have cp : cost v %2=(n+1)%2 := by omega
  have raw : ∀ s : List Frame, s.length ≤ (s.map weight).sum := by
    intro s
    induction s with
    | nil => simp
    | cons f s ih => simp [weight] at *; omega
  have h1 : v.outer.length ≤ cost v := by
    simpa [cost] using (show v.outer.length ≤ 2*v.left.arcs+2*v.right.arcs+(v.outer.map weight).sum by
      have hh := raw v.outer
      omega)
  have c0 : 0<cost v := by omega
  have p := buildOdd (v:=v) (t:=cost v-1) (by omega)
  have m₁ : Move (nested 1) openEven := Move.downL .nil .nil .nil []
  have m₂ : Move openEven (nested 1) := Move.upL .nil .nil .nil []
  by_cases parity : N%2=1
  · refine ⟨nested 1,?_,?_⟩
    · cases m with
      | o => simp [seed,parity]
      | s => exact ⟨1,by omega,by omega,rfl⟩
    · have eql : N-(n+1)=(cost v-1)+2*((N-(n+1)-(cost v-1))/2) := by omega
      rw [eql]; exact twoMore m₁ m₂ p _
  · cases m with
    | o =>
      refine ⟨openEven,by simp [seed,parity],?_⟩
      have p₀ := catPath (onePath m₂) p
      have eql : N-(n+1)=(1+(cost v-1))+2*((N-(n+1)-(1+(cost v-1)))/2) := by omega
      rw [eql]; exact twoMore m₂ m₁ p₀ _
    | s =>
      refine ⟨nested 0,⟨0,by omega,by omega,rfl⟩,?_⟩
      have p₂ := twoMore m₁ m₂ p ((N-(n+1)-cost v)/2)
      have p₃ := catPath (onePath (Move.insert .nil .nil [])) p₂
      change Path (nested 0) _ v at p₃
      convert p₃ using 1; omega

theorem suff (m : Mode) (n N : ℕ) (hn : 1 ≤ n) (h : 3*n+1+n%2 ≤ N) :
    full m N (n+1) := fun v hv _ => allSuff m n N hn h v hv
end OMA.S_oeis_a401694
namespace OMA.S_oeis_a401694

def Forest.ht : Forest → ℕ
  | .nil => 0
  | .node a b => max (a.ht+1) b.ht

theorem ht_cat (a b : Forest) : (a.cat b).ht = max a.ht b.ht := by
  induction a with
  | nil => simp [Forest.ht,Forest.cat]
  | node x y hx hy => simp [Forest.ht,Forest.cat,hy,max_assoc]

theorem arcs_cat (a b : Forest) : (a.cat b).arcs=a.arcs+b.arcs := by
  induction a with
  | nil => simp [Forest.arcs,Forest.cat]
  | node x y hx hy => simp [Forest.arcs,Forest.cat,hy]; omega

def floorHt (f : Frame) := max f.1.ht f.2.ht
def foldHt (d : ℕ) : List Frame → ℕ → ℕ
  | [], h => h
  | f::s, h => foldHt d s (max (floorHt f) (h+d))

theorem fold_lip (d : ℕ) (s : List Frame) {x y c : ℕ} (h : x≤y+c) :
    foldHt d s x ≤ foldHt d s y + c := by
  induction s generalizing x y with
  | nil => exact h
  | cons f s ih =>
    apply ih
    omega

def cap : List Frame → ℕ
  | [] => 1
  | [f] => if f=(.nil,.nil) then 1 else 0
  | _::g::s => cap (g::s)

theorem cap_le (s : List Frame) : cap s ≤ 1 := by
  induction s with
  | nil => decide
  | cons f s ih =>
    cases s with
    | nil => simp [cap]; split <;> omega
    | cons g t => exact ih

def phiD (d : ℕ) (v : State) := foldHt d v.outer (max v.left.ht v.right.ht)
def phi (v : State) := phiD (cap v.outer) v

theorem fold_cost (d : ℕ) (s : List Frame) {x y a b c : ℕ} (h : x≤y+c) (hh : a+c≤b+1) :
    foldHt d s x + a ≤ foldHt d s y + b + 1 := by
  have hh' := fold_lip d s h
  omega

theorem stepD {v w : State} (mv : Move v w) (d : ℕ) (hd : d≤1) :
    phiD d v + cost w ≤ phiD d w + cost v + 1 := by
  cases mv <;> simp only [phiD,foldHt,cost,List.map_cons,List.sum_cons,
    weight,Forest.arcs,arcs_cat] <;> simp only [Forest.ht,ht_cat,floorHt]
  all_goals
    first
    | solve | apply fold_cost (c:=0) <;> omega
    | apply fold_cost (c:=2) <;> omega

theorem stepPhi {v w : State} (mv : Move v w) :
    phi v + cost w ≤ phi w + cost v + 1 := by
  have common (d : ℕ) (hd : d≤1) (hv : phi v=phiD d v) (hw : phi w=phiD d w) :
      phi v+cost w ≤ phi w+cost v+1 := by
    rw [hv,hw]; exact stepD mv d hd
  cases mv <;> rename_i s <;> cases s with
  | nil =>
    apply common (cap ([_] : List Frame)) (cap_le _) rfl rfl
  | cons g t =>
    apply common (cap (g::t)) (cap_le _) rfl rfl

theorem pathPhi {v w : State} {t : ℕ} (p : Path v t w) :
    phi v + cost w ≤ phi w + cost v + t := by
  induction p with
  | refl => omega
  | snoc _ m ih => have hh := stepPhi m; omega

theorem cap_nested (r : ℕ) : cap (nested r).outer = 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    cases r with
    | zero => decide
    | succ r => simpa [nested,List.replicate_succ,cap] using ih

theorem foldRep (r h : ℕ) :
    foldHt 1 (List.replicate r ((.nil,.nil) : Frame)) h = h+r := by
  induction r generalizing h with
  | zero => simp [foldHt]
  | succ r ih => simp [List.replicate_succ,foldHt,floorHt,Forest.ht,ih]; omega

theorem phi_nested (r : ℕ) : phi (nested r)=r := by
  rw [phi,cap_nested]; simp [phiD,nested,Forest.ht,foldRep]

theorem cost_nested (r : ℕ) : cost (nested r)=r := by
  simp [nested,cost,Forest.arcs,weight]

/-- The farthest left root is an isolated pair. -/
def farLeaf : Forest → Bool
  | .nil => false
  | .node a .nil => decide (a=.nil)
  | .node _ (.node b c) => farLeaf (.node b c)

def anchor : List Frame → Forest → Bool
  | [], l => farLeaf l
  | f::s,_ => anchor s f.1

def leadingLeaf (v : State) := anchor v.outer v.left

theorem leaf_cons (a b : Forest) (h : farLeaf b=true) : farLeaf (.node a b)=true := by
  cases b with
  | nil => contradiction
  | node b c => exact h

theorem anchorDown (s : List Frame) (a b : Forest) (h : anchor s b=true) :
    anchor s (.node a b)=true := by
  cases s with
  | nil => exact leaf_cons _ _ h
  | cons => exact h

theorem stepProtected {v w : State} (mv : Move v w) :
    cost w + (if leadingLeaf w then 0 else 2) ≤ cost v + (if leadingLeaf v then 0 else 2) + 1 := by
  cases mv <;> split_ifs <;>
    simp only [cost,List.map_cons,List.sum_cons,weight,Forest.arcs,arcs_cat] <;>
    first | omega | (exfalso; simp only [leadingLeaf,anchor] at *; solve_by_elim [anchorDown])

theorem pathProtected {v w : State} {t : ℕ} (p : Path v t w) :
    cost w + (if leadingLeaf w then 0 else 2) ≤ cost v + (if leadingLeaf v then 0 else 2) +t := by
  induction p with
  | refl => omega
  | snoc _ m ih => have hh := stepProtected m; omega

end OMA.S_oeis_a401694
namespace OMA.S_oeis_a401694

theorem move_bound {v w : State} (h : Move v w) :
    above v ≤ above w+1 ∧ below v ≤ below w+1 ∧ above w  ≤  above v+1 ∧ below w  ≤ below v+1 ∧
    above v%2 = (above w+1)%2 ∧ below v%2=(below w+1)%2 := by
  cases h <;> simp only [above,below,arcs_cat,Forest.arcs,List.map_cons,List.sum_cons] <;> omega

theorem prunedPath {v w : State} {t : ℕ} (p : Path v t w) (s : ℕ)
    (ha : above w ≤ s) (hb : below w ≤ s) : Run s v t w := by
  induction p generalizing s with
  | refl => exact .refl _ _
  | snoc _ mv ih =>
    obtain ⟨h₁,h₂,_⟩ := move_bound mv
    exact .step (ih (s+1) (by omega) (by omega)) mv ha hb

theorem Run.path {s t : ℕ} {v w : State} (p : Run s v t w) : Path v t w := by
  induction p with
  | refl => exact .refl _
  | step _ mv _ _ ih => exact .snoc ih mv

theorem zero_lengths {v : State} (h : above v+below v=0) : v=nested 0 := by
  obtain ⟨l,r,s⟩ := v
  cases s with
  | cons f s => simp [above,below] at h
  | nil =>
    cases l <;> cases r <;> simp [above,below,Forest.arcs,nested] at *

end OMA.S_oeis_a401694
namespace OMA.S_oeis_a401694

def singles : ℕ → Forest
  | 0 => .nil
  | k+1 => .node .nil (singles k)

theorem asingles (k : ℕ) : (singles k).arcs=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [singles,Forest.arcs,ih]; omega

theorem hsingles (k : ℕ) : (singles k).ht ≤ 1 := by
  induction k with
  | zero => decide
  | succ k ih => simp [singles,Forest.ht]; exact ih

def live (s : ℕ) (v : State) := bounded s v ∧ ∃ w, Move v w ∧ bounded (s-1) w

/-- Even layer, all arches isolated. -/
theorem evenWitness (k : ℕ) :
    ∃ v, live (2*k+2) v ∧ cost v=4*k+4 ∧ phi v≤1 := by
  let f := singles k
  let u : State := ⟨.node .nil f,.node .nil f,[]⟩
  have af : f.arcs=k := asingles _
  have hf : f.ht≤1 := hsingles _
  refine ⟨u, ⟨?_,⟨_,Move.joinUp .nil f .nil f [],?_⟩⟩,?_,?_⟩
  · simp [u,bounded,above,below,Forest.arcs,af]; omega
  · simp [bounded,above,below,Forest.arcs,af]
  · simp [u,cost,Forest.arcs,af]; omega
  · simp [u,phi,phiD,foldHt,Forest.ht]; exact hf

/-- Odd layer. A through arc encloses the left isolated arches, while
the right isolated arches lie outside it. -/
theorem oddWitness (k : ℕ) :
    ∃ v, live (2*k+3) v ∧ cost v=4*k+5 ∧ phi v≤1 ∧ leadingLeaf v=false := by
  let f := singles k
  let g := Forest.node .nil f
  let u : State := ⟨g,.nil,[(.nil,g)]⟩
  have af : f.arcs=k := asingles _
  have hf : f.ht≤1 := hsingles _
  refine ⟨u,⟨?_,⟨_,Move.joinL .nil f .nil g [],?_⟩⟩,?_,?_,rfl⟩
  · simp [u,g,bounded,above,below,Forest.arcs,af]; omega
  · simp [g,bounded,above,below,Forest.arcs,Forest.cat,af]; omega
  · simp [u,g,cost,weight,Forest.arcs,af]; omega
  · simp [u,g,phi,phiD,cap,foldHt,floorHt,Forest.ht]; exact hf

/-- A second even-layer witness for the asymmetric even open start.
The leftmost tree begins with a nested pair. -/
theorem openWitness (k : ℕ) :
    ∃ v, live (2*k+4) v ∧ cost v=4*k+8 ∧ leadingLeaf v=false := by
  let f := singles k
  let a : Forest := .node (.node .nil f) .nil
  let g := singles (k+1)
  let u : State := ⟨a,.node .nil g,[]⟩
  have af : f.arcs=k := asingles _
  have ag : g.arcs=k+1 := asingles _
  refine ⟨u,⟨?_,⟨_,Move.joinUp (.node .nil f) .nil .nil g [],?_⟩⟩,?_,rfl⟩
  · simp [u,a,bounded,above,below,Forest.arcs,af,ag]; omega
  · simp [bounded,above,below,Forest.arcs,af,ag]; omega
  · simp [u,a,cost,Forest.arcs,af,ag]; omega

theorem nested_lower {r t : ℕ} {v : State} (p : Path (nested r) t v) (hp : phi v≤1) :
    cost v≤t+1 := by
  have hh := pathPhi p
  rw [phi_nested,cost_nested] at hh
  omega

theorem open_lower {t : ℕ} {v : State} (p : Path openEven t v) (hp : leadingLeaf v=false) :
    cost v≤t := by
  have hh := pathProtected p
  rw [hp] at hh
  have h₁ : cost openEven=2 := rfl
  have h₂ : leadingLeaf openEven=true := rfl
  rw [h₁,h₂] at hh
  simp at hh
  omega

theorem necess (m : Mode) (n N : ℕ) (hn : 1 ≤ n) (hN : n+1 ≤ N)
    (hex : ¬ (m=.o ∧ n=1)) (h : full m N (n+1)) : 3*n+1+n%2 ≤ N := by
  have useN (v : State) (hl : live (n+1) v) := h v hl.1 hl.2
  by_cases odd : n%2=0
  · obtain ⟨k,hk⟩ : ∃ k, n=2*k+2 := ⟨n/2-1,by omega⟩
    obtain ⟨v,hl,hc,hp,hf⟩ := oddWitness k
    have he : n+1=2*k+3 := by omega
    obtain ⟨s,hs,p⟩ := useN v (he ▸ hl)
    cases m with
    | s =>
      obtain ⟨r,_,_,rfl⟩ := hs
      have b := nested_lower p hp
      omega
    | o =>
      change s = if N%2=1 then nested 1 else openEven at hs
      split at hs
      · subst s; have b := nested_lower p hp; omega
      · subst s; have b := open_lower p hf; omega
  · obtain ⟨k,hk⟩ : ∃ k, n=2*k+1 := ⟨n/2,by omega⟩
    obtain ⟨v,hl,hc,hp⟩ := evenWitness k
    have he : n+1=2*k+2 := by omega
    obtain ⟨s,hs,p⟩ := useN v (he ▸ hl)
    cases m with
    | s =>
      obtain ⟨r,_,_,rfl⟩ := hs
      have b := nested_lower p hp
      omega
    | o =>
      change s = if N%2=1 then nested 1 else openEven at hs
      by_cases hpar : N%2=1
      · rw [if_pos hpar] at hs; subst s; have b := nested_lower p hp; omega
      · obtain ⟨j,hj⟩ : ∃ j, n=2*j+3 := ⟨n/2-1,by
          have nh : n≠1 := fun h => hex ⟨rfl,h⟩
          omega⟩
        obtain ⟨w,hwl,hwc,hwf⟩ := openWitness j
        have hej : n+1=2*j+4 := by omega
        obtain ⟨s',hs',p'⟩ := useN w (hej ▸ hwl)
        change s' = if N%2=1 then nested 1 else openEven at hs'
        rw [if_neg hpar] at hs'; subst s'; have b := open_lower p' hwf; omega

end OMA.S_oeis_a401694

namespace OMA.S_oeis_a401694

private theorem side_length_le (s : List Frame) :
    s.length ≤ (s.map (fun f => 2*f.1.arcs+1)).sum := by
  induction s with
  | nil => simp
  | cons p s ih => simp only [List.length_cons,List.map_cons,List.sum_cons];omega

private theorem arcs_eq_zero (a : Forest) (h : a.arcs = 0) : a = .nil := by
  cases a with
  | nil => rfl
  | node u v => simp only [Forest.arcs] at h; omega

private theorem bound_one (w : State) (h : bounded 1 w) : w = nested 1 := by
  rcases w with ⟨a,b,s⟩
  rcases h with ⟨ha,hb,pa,pb,_⟩
  simp only [above,below] at ha hb pa pb
  have hs := side_length_le s
  cases s with
  | nil => simp at pa
  | cons f s =>
    simp only [List.length_cons,List.map_cons,List.sum_cons] at *
    have : s.length = 0 := by omega
    have e := List.length_eq_zero_iff.mp this
    subst s
    simp only [List.map_nil,List.sum_nil,add_zero] at ha hb
    rcases f with ⟨x,y⟩
    rw [arcs_eq_zero a (by omega), arcs_eq_zero b (by omega),
      arcs_eq_zero x (by dsimp at ha;omega),arcs_eq_zero y (by dsimp at hb;omega)]
    rfl

private abbrev tree1 : Forest := .node .nil .nil
private abbrev rightOne : State := ⟨.nil, tree1, []⟩
private abbrev bothOne : State := ⟨tree1, tree1, []⟩

private lemma cat_nonempty (a b c : Forest) : a.cat (.node b c) ≠ .nil := by
  cases a <;> simp [Forest.cat]

private lemma live_two (v : State) (hv : bounded 2 v)
    (hw : ∃ w, Move v w ∧ bounded (2-1) w) :
    v = openEven ∨ v = rightOne ∨ v = bothOne := by
  obtain ⟨w,hm,hb⟩ := hw
  have e := bound_one w hb
  cases hm <;> simp [nested] at e
  all_goals simp_all [cat_nonempty,openEven,bounded,above,below,Forest.arcs]

private lemma small_reach : ∀ v, (v = openEven ∨ v = rightOne ∨ v = bothOne) →
    reached .o 4 2 v := by
  intro v hv
  refine ⟨openEven, rfl, ?_⟩
  rcases hv with rfl | rfl | rfl
  · exact .snoc (.snoc (.refl _) (.upL _ _ _ _)) (.downL _ _ _ _)
  · exact .snoc (.snoc (.refl _) (.upL _ _ _ _)) (.downR _ _ _ _)
  · exact .snoc (.snoc (.refl _) (.insert _ _ _)) (.downR _ _ _ _)

private lemma both_live : bounded 2 bothOne ∧ ∃ w, Move bothOne w ∧ bounded (2-1) w :=
  ⟨by simp [bounded,above,below,Forest.arcs], nested 1, .joinUp _ _ _ _ _,
    by simp [bounded,nested,above,below,Forest.arcs]⟩

private theorem not_move_both : ¬ Move (nested 1) bothOne := by
  intro h; cases h

theorem open_four : full .o 4 2 := fun v hv hw => small_reach v (live_two v hv hw)

theorem open_small_necessary (N : ℕ) (hN : 2 ≤ N) (h : full .o N 2) : 4 ≤ N := by
  by_contra hn
  obtain ⟨start,hs,hp⟩ := h bothOne both_live.1 both_live.2
  interval_cases N
  · change start = openEven at hs
    subst start
    cases hp
  · change start = nested 1 at hs
    subst start
    cases hp with
    | snoc h0 hm => cases h0; exact not_move_both hm

theorem conclude_threshold
  (suff : ∀ (m : Mode) (n N : ℕ), 1 ≤ n → 3*n+1+n%2 ≤ N → full m N (n+1))
  (necess : ∀ (m : Mode) (n N : ℕ), 1 ≤ n → n+1 ≤ N →
    ¬ (m=.o ∧ n=1) → full m N (n+1) → 3*n+1+n%2 ≤ N)
  (m : Mode) (n N : ℕ) (hn : 1 ≤ n) (hN : n+1 ≤ N) :
  full m N (n+1) ↔ threshold m n ≤ N := by
  by_cases e : m=.o ∧ n=1
  · rcases e with ⟨rfl,rfl⟩
    change full .o N 2 ↔ 4 ≤ N
    refine ⟨open_small_necessary N hN, fun h => ?_⟩
    rcases eq_or_lt_of_le h with rfl | h
    · exact open_four
    · exact suff .o 1 N (by decide) (by omega)
  · simpa [threshold,e] using Iff.intro (necess m n N hn hN e) (suff m n N hn)

private def forestOfSize (k : ℕ) : Set Forest := {a | a.arcs ≤ k}

private lemma finite_forests (k : ℕ) : (forestOfSize k).Finite := by
  induction k with
  | zero =>
    apply (Set.finite_singleton Forest.nil).subset
    intro a h
    exact arcs_eq_zero a (Nat.eq_zero_of_le_zero h)
  | succ k ih =>
    have h := (ih.prod ih).image (fun p : Forest × Forest => Forest.node p.1 p.2)
    apply (h.insert Forest.nil).subset
    intro a ha
    cases a with
    | nil => exact Set.mem_insert _ _
    | node x y =>
      have hxy : 1+x.arcs+y.arcs ≤ k+1 := ha
      exact Or.inr ⟨(x,y), ⟨show x.arcs ≤ k by omega,show y.arcs ≤ k by omega⟩,rfl⟩

private def framesOfSize (k : ℕ) : Set (List Frame) := {s |
    (s.map (fun f => 2*f.1.arcs+1)).sum ≤ k ∧
    (s.map (fun f => 2*f.2.arcs+1)).sum ≤ k}

private lemma finite_frames (k : ℕ) : (framesOfSize k).Finite := by
  induction k with
  | zero =>
    apply (Set.finite_singleton ([] : List Frame)).subset
    intro s hs
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ((side_length_le s).trans hs.1))
  | succ k ih =>
    have hf := finite_forests k
    have hp := (((hf.prod hf).prod ih).image (fun p : Frame × List Frame => p.1::p.2))
    apply (hp.insert []).subset
    intro s hs
    cases s with
    | nil => exact Set.mem_insert _ _
    | cons p ps =>
      obtain ⟨ha,hb⟩ := hs
      simp only [List.map_cons,List.sum_cons] at ha hb
      exact Or.inr ⟨(p,ps),⟨⟨show p.1.arcs ≤ k by omega, show p.2.arcs ≤ k by omega⟩,
        ⟨by dsimp;omega,by dsimp;omega⟩⟩,rfl⟩

lemma finite_bounded_states (s : ℕ) : {v : State | bounded s v}.Finite := by
  have h := finite_forests s
  have f := (((h.prod h).prod (finite_frames s)).image (fun p : Frame × List Frame =>
    (⟨p.1.1,p.1.2,p.2⟩ : State)))
  apply f.subset
  rintro ⟨a,b,os⟩ ⟨ha,hb,_⟩
  simp only [above,below] at ha hb
  exact ⟨((a,b),os), ⟨⟨show a.arcs ≤ s by omega, show b.arcs ≤ s by omega⟩,
    ⟨by dsimp;omega,by dsimp;omega⟩⟩,rfl⟩

/-- Pairs of cut words joined by one move into the next layer. -/
def reachedBuckets (m : Mode) (N s : ℕ) : Set (State × State) :=
  {p | p ∈ buckets s ∧ reached m N s p.1}

lemma finite_buckets (s : ℕ) : (buckets s).Finite :=
  ((finite_bounded_states s).prod (finite_bounded_states (s-1))).subset (fun _ h => ⟨h.1,h.2.2⟩)

lemma bucket_count_le (m : Mode) (N s : ℕ) :
    (reachedBuckets m N s).ncard ≤ (buckets s).ncard :=
  Set.ncard_le_ncard (fun _ h => h.1) (finite_buckets s)

lemma bucket_count_eq_iff (m : Mode) (N s : ℕ) :
    (reachedBuckets m N s).ncard = (buckets s).ncard ↔ full m N s := by
  have sub : reachedBuckets m N s ⊆ buckets s := fun _ h => h.1
  constructor
  · intro h v hv hw
    obtain ⟨w,hm,hb⟩ := hw
    have eq := Set.eq_of_subset_of_ncard_le sub h.ge (finite_buckets s)
    have hit : (v,w) ∈ reachedBuckets m N s := eq.symm ▸ (show (v,w) ∈ buckets s from ⟨hv,hm,hb⟩)
    exact hit.2
  · intro h
    have eq : reachedBuckets m N s = buckets s := Set.Subset.antisymm sub
      (fun p hp => ⟨hp,h p.1 hp.1 ⟨p.2,hp.2⟩⟩)
    rw [eq]

/-- The winding-zero seed may supply an insertion on the very first crossing. -/
def actualBuckets (m : Mode) (N s : ℕ) : Set (State × State) :=
  {p | (bounded s p.1 ∨ p.1 = nested 0) ∧ reached m N s p.1 ∧ Move p.1 p.2 ∧ bounded (s-1) p.2}

private lemma out_empty (w : State) (hw : Move (nested 0) w) : w = nested 1 := by
  cases hw; rfl

private lemma no_move_empty (v : State) (hw : Move v (nested 0)) : False := by
  generalize e : nested 0 = w at hw
  cases hw <;> simp [nested] at e
  · exact cat_nonempty _ _ _ e.1.symm
  · exact cat_nonempty _ _ _ e.2.1.symm

private lemma empty_reached {m : Mode} {N s : ℕ} (hs : s ≤ N)
    (h : reached m N s (nested 0)) : m=.s ∧ N=s ∧ s%2=0 := by
  obtain ⟨a,ha,hp⟩ := h
  have ht : N-s=0 := by
    generalize et : N-s=t at hp ⊢
    cases hp with
    | refl => rfl
    | snoc _ hm => exact False.elim (no_move_empty _ hm)
  have e : N=s := by omega
  subst N
  rw [Nat.sub_self] at hp
  cases hp
  cases m with
  | o =>
    simp only [seed] at ha
    split at ha <;> simp [nested,openEven] at ha
  | s =>
    obtain ⟨r,_,hr,e⟩ := ha
    have z := congrArg (fun v : State=>v.outer.length) e
    simp [nested] at z
    exact ⟨rfl,rfl,by omega⟩

private lemma actual_sub (m : Mode) (N s : ℕ) :
    actualBuckets m N s ⊆ insert (nested 0,nested 1) (reachedBuckets m N s) := by
  rintro ⟨v,w⟩ ⟨hv,hreach,hm,hb⟩
  rcases hv with hv|hv
  · exact Or.inr ⟨⟨hv,hm,hb⟩,hreach⟩
  · change v = nested 0 at hv
    subst v
    exact Or.inl (Prod.ext rfl (out_empty _ hm))

private lemma reached_sub_actual (m : Mode) (N s : ℕ) :
    reachedBuckets m N s ⊆ actualBuckets m N s := by
  intro p h
  exact ⟨Or.inl h.1.1,h.2,h.1.2⟩

private lemma actual_eq_regular {m : Mode} {N s : ℕ} (hs : s ≤ N)
    (h : ¬(m=.s ∧ N=s ∧ s%2=0)) : actualBuckets m N s = reachedBuckets m N s := by
  apply Set.Subset.antisymm _ (reached_sub_actual _ _ _)
  intro p hp
  rcases hp.1 with hv | hv
  · exact ⟨⟨hv,hp.2.2⟩,hp.2.1⟩
  · exact False.elim (h (empty_reached hs (hv ▸ hp.2.1)))

private lemma first_not_one {s : ℕ} {v : State} (hv : v = openEven ∨ v = rightOne) :
    ¬ reached .s s s v := by
  rintro ⟨a,⟨r,_,_,e⟩,hp⟩
  rw [Nat.sub_self] at hp
  cases hp
  rcases hv with rfl | rfl <;> simp [nested,openEven] at e

private lemma first_two_missing (s : ℕ) (hs : 2 ≤ s) (he : s%2=0) :
    (reachedBuckets .s s s).ncard + 2 ≤ (buckets s).ncard := by
  let l : State × State := (openEven,nested 1)
  let r : State × State := (rightOne,nested 1)
  let t := reachedBuckets .s s s
  have f := finite_buckets s
  have st : t ⊆ buckets s := fun _ h => h.1
  have ft := f.subset st
  have missL : l ∉ t := fun h => first_not_one (Or.inl rfl) h.2
  have ne : r ≠ l := by decide
  have missR : r ∉ insert l t := fun h => h.elim ne (fun z=>first_not_one (Or.inr rfl) z.2)
  have hh : (s-1)%2 = 1 := by omega
  have endB : bounded (s-1) (nested 1) := by
    simp [bounded,nested,above,below,Forest.arcs,hh];omega
  have startL : bounded s openEven := by simp [bounded,openEven,above,below,Forest.arcs,he,hs]
  have startR : bounded s rightOne := by simp [bounded,above,below,Forest.arcs,he,hs]
  have hl : l ∈ buckets s := ⟨startL,.upL _ _ _ _,endB⟩
  have hr : r ∈ buckets s := ⟨startR,.upR _ _ _ _,endB⟩
  have z := Set.ncard_le_ncard (Set.insert_subset hr (Set.insert_subset hl st)) f
  rwa [Set.ncard_insert_of_notMem missR (ft.insert l),Set.ncard_insert_of_notMem missL ft] at z

lemma actual_count {m : Mode} {N s : ℕ} (hs : 2 ≤ s) (hN : s ≤ N) :
    (actualBuckets m N s).ncard ≤ (buckets s).ncard ∧
    ((actualBuckets m N s).ncard = (buckets s).ncard ↔ full m N s) := by
  by_cases e : m=.s ∧ N=s ∧ s%2=0
  · obtain ⟨hm,hn,he⟩ := e
    subst m
    subst N
    have h := first_two_missing s hs he
    have f := (finite_buckets s).subset (show reachedBuckets .s s s ⊆ buckets s from fun _ a => a.1)
    have j := Set.ncard_le_ncard (actual_sub .s s s) (f.insert _)
    have k := Set.ncard_insert_le (nested 0,nested 1) (reachedBuckets .s s s)
    refine ⟨by omega, ?_⟩
    rw [← bucket_count_eq_iff]
    omega
  · rw [actual_eq_regular hN e]
    exact ⟨bucket_count_le _ _ _,bucket_count_eq_iff _ _ _⟩

/-- Upper bound and sharp attainment criterion for every actual transfer layer. -/
theorem counts_threshold
    (suff : ∀ (m : Mode) (n N : ℕ), 1 ≤ n → 3*n+1+n%2 ≤ N → full m N (n+1))
    (necess : ∀ (m : Mode) (n N : ℕ), 1 ≤ n → n+1 ≤ N →
      ¬ (m=.o ∧ n=1) → full m N (n+1) → 3*n+1+n%2 ≤ N)
    (m : Mode) (n N : ℕ) (hn : 1 ≤ n) (hN : n+1 ≤ N) :
    (actualBuckets m N (n+1)).ncard ≤ (buckets (n+1)).ncard ∧
    ((actualBuckets m N (n+1)).ncard = (buckets (n+1)).ncard ↔ threshold m n ≤ N) := by
  have h := actual_count (m:=m) (by omega : 2≤n+1) hN
  exact ⟨h.1, h.2.trans (conclude_threshold suff necess m n N hn hN)⟩

end OMA.S_oeis_a401694
namespace OMA.S_oeis_a401694

theorem transfers_eq (m : Mode) (N n : ℕ) : transfers m N (n+1)=actualBuckets m N (n+1) := by
  ext p
  constructor
  · rintro ⟨⟨v,hv,hr⟩,mv,ho⟩
    refine ⟨?_,⟨v,hv,hr.path⟩,mv,ho⟩
    obtain ⟨h₁,h₂,_,_,pa,pb⟩ := move_bound mv
    obtain ⟨ha,hb,pta,ptb,_⟩ := ho
    by_cases he : above p.1+below p.1=0
    · exact Or.inr (zero_lengths he)
    · exact Or.inl ⟨by omega,by omega,by omega,by omega,by omega⟩
  · rintro ⟨hs,⟨v,hv,hr⟩,mv,ho⟩
    refine ⟨⟨v,hv,prunedPath hr _ ?_ ?_⟩,mv,ho⟩
    · rcases hs with h | h
      · exact h.1
      · simp [h,nested,above,Forest.arcs]
    · rcases hs with h | h
      · exact h.2.1
      · simp [h,nested,below,Forest.arcs]

theorem sharp (m : Mode) (n N : ℕ) (hn : 1 ≤ n) (hN : n+1 ≤ N) :
    (transfers m N (n+1)).ncard  ≤  (buckets (n+1)).ncard ∧
    ((transfers m N (n+1)).ncard=(buckets (n+1)).ncard ↔ threshold m n ≤ N) := by
  rw [transfers_eq]
  exact counts_threshold suff necess m n N hn hN

end OMA.S_oeis_a401694
namespace OMA.S_oeis_a401694
private theorem nested_lengths (r : ℕ) : above (nested r)=r ∧ below (nested r)=r := by
  simp [above,below,nested,Forest.arcs]

private theorem runBound {m : Mode} {N s : ℕ} (hs : 2≤ s) (hN : s≤N) {v : State}
    (hv : v∈actualStates m N s) : bounded s v ∨ v=nested 0 := by
  obtain ⟨u,hu,hp⟩ := hv
  have h₀ : above u%2=N%2 ∧ below u%2=N%2 ∧ above u≤N ∧ below u≤N := by
    cases m with
    | o =>
      change u=if N%2=1 then nested 1 else openEven at hu
      split at hu <;> subst u <;> simp [above,below,nested,openEven,Forest.arcs] <;> omega
    | s =>
      obtain ⟨r,hr,hpar,rfl⟩ := hu
      rw [(nested_lengths r).1,(nested_lengths r).2]; omega
  have par {t : ℕ} {w : State} (p : Path u t w) :
      (above w+t)%2=N%2 ∧ (below w+t)%2=N%2 := by
    induction p with
    | refl => simpa using And.intro h₀.1 h₀.2.1
    | snoc _ mv ih => obtain ⟨_,_,_,_,hl,hr⟩ := move_bound mv; omega
  obtain ⟨ha,hb⟩ := par hp.path
  by_cases e : above v+below v=0
  · exact Or.inr (zero_lengths e)
  have bounds : above v≤ s ∧ below v≤ s := by
    generalize eq : N-s=t at hp
    cases hp with
    | refl => omega
    | step _ _ hl hr => exact ⟨hl,hr⟩
  exact Or.inl ⟨bounds.1,bounds.2,by omega,by omega,by omega⟩

private theorem state_zero (f : Forest) (h : f.arcs=0) : f=.nil := by
  cases f <;> simp [Forest.arcs] at *

private theorem regular_zero {N s : ℕ} {m : Mode} (h : s≤N)
    (ha : nested 0∈actualStates m N s) : m=.s ∧ N=s ∧ s%2=0 := by
  obtain ⟨u,hu,hp⟩ := ha
  -- No transfer can yield an empty forest.
  have bad {x : State} (p : Move x (nested 0)) : False := by
    generalize e : nested 0 = w at p
    cases p <;> simp [nested] at e
    all_goals rename_i a _ _ _ _; cases a <;> simp [Forest.cat] at e
  have tz : N-s=0 := by
    generalize ee : N-s=t at hp ⊢
    cases hp with
    | refl => rfl
    | step _ mv _ _ => exact (bad mv).elim
  have en : N=s := by omega
  subst N
  rw [Nat.sub_self] at hp
  cases hp
  cases m with
  | o => simp only [seed] at hu; split at hu <;> simp [nested,openEven] at hu
  | s =>
    obtain ⟨r,_,hr,e⟩ := hu
    have hlen := congrArg (fun v : State => v.outer.length) e
    simp [nested] at hlen
    exact ⟨rfl,rfl,by omega⟩

private theorem smallAll (v : State) (h : bounded 2 v) : reached .o 4 2 v := by
  have sLen (s : List Frame) : s.length≤(s.map (fun f=>2*f.1.arcs+1)).sum := by
    induction s with
    | nil => simp
    | cons f s ih => simp; omega
  rcases v with ⟨l,r,s⟩
  rcases h with ⟨ha,hb,pa,pb,hpos⟩
  simp only [above,below] at *
  have hs := sLen s
  cases s with
  | nil =>
    simp only [List.map_nil,List.sum_nil,add_zero] at *
    have go (a : Forest) (h : a.arcs≤1) : a=.nil ∨ a=.node .nil .nil := by
      cases a with
      | nil => exact Or.inl rfl
      | node a b => simp only [Forest.arcs] at h; rw [state_zero a (by omega),state_zero b (by omega)]; exact Or.inr rfl
    rcases go l (by omega) with rfl | rfl <;> rcases go r (by omega) with rfl | rfl
    · simp [Forest.arcs] at hpos
    all_goals refine ⟨openEven,rfl,?_⟩
    · exact .snoc (.snoc (.refl _) (.upL _ _ _ _)) (.downR _ _ _ _)
    · exact .snoc (.snoc (.refl _) (.upL _ _ _ _)) (.downL _ _ _ _)
    · exact .snoc (.snoc (.refl _) (.insert _ _ _)) (.downR _ _ _ _)
  | cons f s =>
    cases s with
    | nil => simp at pa
    | cons g s =>
      simp only [List.length_cons,List.map_cons,List.sum_cons] at *
      have len : s.length=0 := by omega
      rw [List.length_eq_zero_iff] at len
      subst s
      simp only [List.map_nil,List.sum_nil] at *
      obtain ⟨a,b⟩ := f; obtain ⟨c,d⟩ := g
      dsimp at ha hb
      rw [state_zero l (by omega),state_zero r (by omega),state_zero a (by omega),
        state_zero b (by omega),state_zero c (by omega),state_zero d (by omega)]
      exact ⟨openEven,rfl,.snoc (.snoc (.refl _) (.upL _ _ _ _)) (.insert _ _ _)⟩

private theorem firstCard (s : ℕ) (hs : 2≤ s) (he : s%2=0) :
    (actualStates .s s s).ncard < {v : State | bounded s v}.ncard := by
  let A := actualStates .s s s
  let B := {v : State | bounded s v}
  let t := A ∩ B
  let r : State := ⟨.nil,.node .nil .nil,[]⟩
  have f : B.Finite := finite_bounded_states s
  have ft : t.Finite := f.subset (Set.inter_subset_right)
  have abs (v : State) (hv : v=openEven ∨ v=r) : v∉A := by
    rintro ⟨u,⟨k,_,_,e⟩,hp⟩
    rw [Nat.sub_self] at hp
    cases hp
    rcases hv with rfl | rfl <;> simp [nested,openEven,r] at e
  have missL : openEven ∉ t := fun h => abs _ (Or.inl rfl) h.1
  have missR : r ∉ insert openEven t := by
    rintro (h|h)
    · exact (show r ≠ openEven by decide) h
    · exact abs _ (Or.inr rfl) h.1
  have lB : openEven∈B := by simp [B,bounded,above,below,openEven,Forest.arcs,he,hs]
  have rB : r∈B := by simp [B,r,bounded,above,below,Forest.arcs,he,hs]
  have got := Set.ncard_le_ncard (Set.insert_subset rB (Set.insert_subset lB (show t⊆B from Set.inter_subset_right))) f
  rw [Set.ncard_insert_of_notMem missR (ft.insert _),Set.ncard_insert_of_notMem missL ft] at got
  have sub : A⊆insert (nested 0) t := by
    intro v hv
    rcases runBound hs (le_refl s) hv with b | b
    · exact Or.inr ⟨hv,b⟩
    · exact Or.inl b
  have got' := Set.ncard_le_ncard sub (ft.insert _)
  have e := Set.ncard_insert_le (nested 0) t
  change A.ncard < B.ncard
  omega

theorem stateSharp (m : Mode) (n N : ℕ) (hn : 1≤n) (hN : n+1≤N) :
    (actualStates m N (n+1)).ncard ≤ {v : State | bounded (n+1) v}.ncard ∧
    ((actualStates m N (n+1)).ncard={v : State | bounded (n+1) v}.ncard ↔ threshold m n≤N) := by
  let A := actualStates m N (n+1)
  let B := {v : State | bounded (n+1) v}
  change A.ncard≤B.ncard ∧ (A.ncard=B.ncard ↔ threshold m n≤N)
  by_cases z : nested 0∈A
  · obtain ⟨hm,en,ee⟩ := regular_zero hN z
    subst m
    subst N
    have smaller : A.ncard<B.ncard := firstCard _ (by omega) ee
    have tt : threshold .s n=3*n+1+n%2 := by simp [threshold]
    rw [tt]
    omega
  · have sub : A⊆B := by
      intro v hv
      rcases runBound (by omega : 2≤n+1) hN hv with b|b
      · exact b
      · exact (z (b ▸ hv)).elim
    have f : B.Finite := finite_bounded_states _
    refine ⟨Set.ncard_le_ncard sub f,?_⟩
    constructor
    · intro he
      have eq := Set.eq_of_subset_of_ncard_le sub he.ge f
      apply (conclude_threshold suff necess m n N hn hN).mp
      intro v hv _
      obtain ⟨u,hu,hp⟩ := (show v∈A from eq.symm ▸ (show v∈B from hv))
      exact ⟨u,hu,hp.path⟩
    · intro th
      apply congrArg Set.ncard
      apply Set.Subset.antisymm sub
      intro v hv
      have reachedV : reached m N (n+1) v := by
        by_cases ex : m=.o ∧ n=1
        · obtain ⟨rfl,rfl⟩ := ex
          change 4≤N at th
          obtain rfl | hh := eq_or_lt_of_le th
          · exact smallAll v hv
          · exact allSuff _ _ _ (by omega) (by omega) v hv
        · exact allSuff _ _ _ hn (by simpa [threshold,ex] using th) v hv
      obtain ⟨u,hu,hp⟩ := reachedV
      exact ⟨u,hu,prunedPath hp _ hv.1 hv.2.1⟩

end OMA.S_oeis_a401694

theorem OMA.solution : type_of% @OMA.S_oeis_a401694.main := fun m n N h hN => ⟨OMA.S_oeis_a401694.sharp m n N h hN, OMA.S_oeis_a401694.stateSharp m n N h hN⟩
