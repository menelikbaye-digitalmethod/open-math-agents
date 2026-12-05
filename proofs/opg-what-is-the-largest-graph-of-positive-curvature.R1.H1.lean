import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R1
/-! The 208-vertex map with face sizes 3, 5, 7 and 39 is the example of Luca Ghidelli, arXiv:1708.08502. The dart tables below give its rotation system. -/
-- Original Lean proof and dart certificate: Kay0k1 (#98073).
namespace PccRacer
inductive B where
  | l (n : ℕ)
  | b (l r : B)

def chunk : B → ℕ → ℕ
  | .l n, _ => n
  | .b l r, k => if k%2 = 0 then chunk l (k/2) else chunk r (k/2)

def word (t : B) (i : ℕ) := (chunk t (i/128) >>> (16*(i%128))) % 65536

def allAt (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, i => if f i then allAt f n (i+1) else false

def Seg (f : ℕ → Bool) (lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → f i = true

theorem cert {f : ℕ → Bool} {n lo : ℕ} (h : allAt f n lo = true) : Seg f lo (lo+n) := by
  induction n generalizing lo with
  | zero => intro i h1 h2; omega
  | succ n ih =>
    simp only [allAt] at h
    split at h
    next yes =>
      intro i h1 h2
      by_cases e : i=lo
      · simpa [e] using yes
      · exact ih h i (by omega) (by omega)
    next no => contradiction

theorem join {f : ℕ → Bool} {lo mid hi : ℕ} (L : Seg f lo mid) (R : Seg f mid hi) :
    Seg f lo hi := by
  intro i l h
  by_cases m : i < mid
  · exact L i l m
  · exact R i (by omega) h
end PccRacer
namespace PccRacer
/-! The orientation-preserving rotation of order 13 gives 16 vertices and
60 darts per sector. A destination code stores its sector shift and vertex
within that sector. Dart reversal uses the destination sector. The parent
tree uses one edge from the preceding sector to each sector root.
The face tables encode the boundary cycles of this same rotation system. -/
def localEntry (data width i : ℕ) := (data >>> (width*i)) % (2^width)
def srcN (i : ℕ) := i/60*16 + localEntry 0xfffeeeddddccccbbbbaaaa99998888777766665555444333322221111000 4 (i%60)
def dstN (i : ℕ) :=
  let c := localEntry 0xe0c1d0b0f0dcc0b0ecf0a1b1d0fcc080e0d0906170c05060a080705090bc60508ca03170a0902090807011003010406020001030500040302c40102 8 (i%60)
  ((i/60 + c/16)%13)*16 + c%16
def revN (i : ℕ) := dstN i/16*60 + localEntry 0xdeecabef3beadb99add7ac1ee348d76b1516a5f6d38ac61286731da241e581c1423443d92000cb54144e25018a 6 (i%60)
def rotN (i : ℕ) := i/60*60 + localEntry 0xe7beb6e37cb5d33bb1c2faadb2b9a9a278a59237a181f69d71b5996174955133d140b38d307289203185100081 6 (i%60)
def rinvN (i : ℕ) := i/60*60 + localEntry 0xeb9ef7db8d33cb5c2fbb1b2baada279a99238a581f7a171b69d61759951349540f44d30b389207285103181002 6 (i%60)
def localVN (i : ℕ) := localEntry 0x924e4e4e4e4e4e4e4e4e4939393924 2 (i%60)
def offsetVN (i : ℕ) := i/16*60 + localEntry 0xe76caeaa689e69648f2c70c0 6 (i%16)
def degreeN (i : ℕ) := localEntry 0x6e4924923923 3 (i%16)
def faceTab : B := (.b (.b (.b (.b (.l 0x150215060d11140d14100f1014130e12110d0c0d100f090a0e0d05090d0807080d0c00070c0b060a090505080700020604040605030103050002040301020100) (.l 0x8e8b8a8b8e817b8a817f898d8c88888b8a7b028987878988868586887b0287868502857b8083148014827682147581848380738082767e7f81807a7e807d7c7d)) (.b (.l 0x524302514f4f51504e4d4e5043024f4e4d024d43484b1448144a3e4a143d494c4b483b484a3e46474948424648454445483b35443b3943474642424544350243) (.l 0xb61314b614b7aeb714ad0c0f))) (.b (.b (.l 0x3231323427023332310231272c2f142c142e222e14212d302f2c1f2c2e222a2b2d2c262a2c2928292c1f19281f1d272b2a262629281902272525272624232426) (.l 0xaca0a8a9abaaa4a8aaa7a6a7aa9d97a69d9ba5a9a8a4a4a7a69702a5a3a3a5a4a2a1a2a49702a3a2a102a1979c9f149c149e929e14919da09f9c8f9c9e929a9b)) (.l 0x65636d71706c6c6f6e5f026d6b6b6d6c6a696a6c5f026b6a6902695f6467146414665a661459656867645764665a626365645e62646160616457516057555f63))) (.b (.b (.b (.l 0x19022524230223191e21141e1420122014111f22211e0e1e20121c1d1f1e181c1e1b1a1b1e0e061a0e0a191d1c18181b1a060219171719181615161806021716) (.l 0x9d9c969a9c9998999c8f89988f8d979b9a96969998890297959597969493949689029594930293898e91148e1490849014838f92918e818e90848c8d8f8e888c)) (.l 0x625e5e616051025f5d5d5f5e5c5b5c5e51025d5c5b025b515659145614584c58144b575a59564956584c54555756505456535253564943524947515554505053)) (.b (.b (.l 0x41414342403f4042350241403f023f353a3d143a143c303c142f3b3e3d3a2d3a3c3038393b3a34383a3736373a2d27362d2b3539383434373627023533333534) (.l 0x13b6abb6b7aeb50b0cb6b2b5b6b4b3b4b6aba5b3aba9000bb5b2b2b4b3a50200b1b100b2b0afb0b2a502b1b0af02afa5aaad14aa14aca0ac149fabaeadaa9daa)) (.l 0x80736d7c73717b7f7e7a7a7d7c6d027b79797b7a7877787a6d0279787702776d727514721474687414677376757265727468707173726c70726f6e6f72655f6e))))
def faceN (i : ℕ) := (chunk faceTab (i/64) >>> (8*(i%64))) % 256
def localFTab : B := (.b (.b (.b (.b (.l 0x640021020850410420001000030860000420020c20410420010c2000180002100002941042001042080066000040000) (.l 0x410420021420411800021000042810420010420800cb00004c0021026856410826011000030c60010420020c2041042)) (.b (.l 0x45810420010420800d70000580021023853410823011000030c60010420020c2041042002142041180002100004641) (.l 0x1019859410829010c2))) (.b (.b (.l 0x420800dd00005e0021022051c10821811000030c60010420020c20410420021420411800021000047c1042001042080) (.l 0x10420020c20410420021420411800021000041010420010420800c50000460021028057c10827811000030c6001042)) (.l 0x411800021000044010420010420800d10000520021025054c10824811000030c60010420020c2041042002142041180))) (.b (.b (.b (.l 0xe00000610021021451010820c11000030c60010420020c20410420021420411800021000048810420010420800e3000) (.l 0x20c20410420021420411800021000041c10420010420800c80000490021027457010826c11000030c60010420020c2)) (.l 0x21000044c10420010420800d40000550021024454010823c11000030c60010420020c2041042002142041180002100)) (.b (.b (.l 0x420010420800da00005b0021022c52810822411000030c60010420020c2041042002142041180002100004701042001) (.l 0x830c60010411020c20410420021420411020021000040460421410420800c20000430021028c58810828411000030c6)) (.l 0x21420411800021000043410420010420800ce00004f0021025c55810825411000030c60010420020c2041042002142))))
def localFN (i : ℕ) := (chunk localFTab (i/64) >>> (6*(i%64))) % 64
def offsetFTab : B := (.b (.b (.l 0x4ed384d5324b52648d204751a44d0e42d08415023fcfc3dcf03b4ea39ce4374d8354d233ccc324c6304ba2dcb42c4ae29ca227c9c264721bc6c1a46618c5e15c5213c4c1244610c3c0dc340c40a01c00) (.l 0xc2702bfefcbe6f4bc6eebaee8b96e2b76d6b4ed0b36cab0ebeaeeb8ad6b2abeaca9ea0a769aa5e94a3688a16829fe7c9e6769c66a99e649865e95e5293e4c9264690e408ee34)) (.l 0x8c62e8ae288861c8661684e108360a815fe7edf87d5f27ade678de0775da75dd473dc8715c26fdbc6d5b06b5aa69da46859e6659263d8c625865fd7a5dd745c56e5ad6858d5c5655654d50525445053e))
def offsetFN (i : ℕ) := (chunk offsetFTab (i/64) >>> (10*(i%64))) % 1024
def faceDTab : B := (.b (.b (.b (.b (.l 0x10c3c0400d054250580c0200e03c050240b010060443e1084d1e87e224b62e8c53c8f64052e4c93d5a96e5e5a66a9b5789e67c61e88a2d96a5e9a696a6aa5b4ad6b840202803006e0b76e90741201c00) (.l 0x846498ea3781e0c8621b83a0680dff822367e204825f7802027d1fc805f37e6398ba23871f07b5f5815f67b1e87b9ef795e97ade47a9e378615829d477a1274dd8769cf7560d7f9fb72dd0771df749ca)) (.b (.l 0x3ecf43e8f33c525468e43b92238ce83a8df3951d4390b36ce03b0ef388da35cd33710a330d8374cb350d6320d0354c73350d408f73c0c4304c9364ca300bc308c32e4bd2fcb82f8b72d4e9378a82c8e6) (.l 0xc1306beefcc230bbfaf6bceefbd2f9))) (.b (.b (.l 0x1d0771a86217c5b1909215060194531705e140581744f154952287f1e04c1245118452120441284b1044511c401183f0f709c1f03b36cbb1e91a3e8b9565393e1985e13775db75da167d9b5956357d29) (.l 0xa829ca8aa3a669da7e98a7a97a56c9afa88a4ac6a1e8ca3a83a26c1acaaf9fe84a4293a1a7e9ee77a02ae9c27ca066f9e27a9b2749e66b9c6b1a9a9ba52689966d9f66e9926099a679766198e5c98a5b)) (.l 0x5f1846257b605c16d9ab691785d57d6357e5d1705d9775b5715cd6c5c96b5a59d6495c5999a56d6058957575956198354d58591675695253d4b5518251150555435314e501485353f515855e96f5a13c))) (.b (.b (.b (.l 0x49d233b4eb39cb12bcab1d4731bc390dc33bff0a0c871198300e86e0bc340d82bc00350a8311a45a15c270b0380ec2e0982307ef7c042d0781bba2f806828158180902905c20088140702104c191644e) (.l 0x9668da0a4c95a8a92e5094a47936859da7390e489525792a428fe3b912728d240916338f23e8c2388f62f8d6759aa5f9622c8a631906328a2248aa2b8862589e2089a1f8765191a1086a4e83e1485a0b)) (.l 0x4e541545424e1344e93b4c5354dd304d92f4b561559204a95e47d244991b485595294745d1c4a12b4791644d0f461464211446507441124110c44503425494f9334b1003f505455063f0f83f8ff3d4f9)) (.b (.b (.l 0x29cac2b8a32a4e1348cf27ca42c0b32989e26c97280ce2409c2848f2609a230942648b244d1318bb2d0882148d2748e21080218871f48120c7c2087b1e4ad2886c1d8aa1ac701c8671b4a52589318c68) (.l 0xb9ef0bcae4bb2f1b8ee5bd6e6b72d8b7adfb56d9b6ed4b6ad3b4705beac4b3b02b0ec8b2abfb16fdbbaebaeec0b32cfb0abaadeb3af2eaab2b8af6abad2b6aa2b0ad6a7ab6edb8ad7b42a4a86a9ae6aa)) (.l 0x71dc3731fa6f1c8735bb711c66e1c0715b76f5fd7c9e7781b46c5b9725ba6c1ac6c9b36a5ad6bda86b9a7695d973998689d665d9c67993665d1709bf63d94681a36598e62d87641be6018c6457f6218a))))
def faceDN (i : ℕ) := (chunk faceDTab (i/64) >>> (10*(i%64))) % 1024
def sizeTab : B := (.b (.b (.l 0xc30c31470c30c31c50c30c30c31470c30c31c50c30c30c31470c30c31c50c30e70c30c30c51c50c30c30c71430e70c7) (.l 0xc70c30c50c30c30c31470c30c31c50c30c30c31470c30c31c50c30c30c31470c30c31c50c30c30c3147)) (.l 0xc30c31c50c30c30c31470c30c31c50c30c30c31470c30c31c50c30c30c31470c30c31c50c30c30c31470c30c31c50c3))
def sizeN (i : ℕ) := (chunk sizeTab (i/64) >>> (6*(i%64))) % 64
def parentDN (i : ℕ) :=
  (if i%16=0 then i/16-1 else i/16)*60 + localEntry 0xbabaa679751348c1c5103050 6 (i%16)

end PccRacer
namespace PccRacer

def walkN {X : Type} (f : X → X) (x : X) : ℕ → X
  | 0 => x
  | n+1 => f (walkN f x n)

theorem orbit_labels {D A L : Type} [Finite A] (p : Equiv.Perm A) (e : D ≃ A)
    (s : D → D) (lab : D → L) (rep : L → D) (steps : D → ℕ)
    (act : ∀ d, p (e d) = e (s d)) (keep : ∀ d, lab (s d) = lab d)
    (hit : ∀ d, walkN s (rep (lab d)) (steps d) = d) (x y : D) :
    p.SameCycle (e x) (e y) ↔ lab x = lab y := by
  have pw (d : D) (n : ℕ) : (p^n) (e d) = e (walkN s d n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,ih,act]; rfl
  have stable (d : D) (n : ℕ) : lab (walkN s d n) = lab d := by
    induction n with
    | zero => rfl
    | succ n ih => exact (keep _).trans ih
  have goes (d : D) : p.SameCycle (e (rep (lab d))) (e d) :=
    ⟨((steps d : ℕ) : ℤ),by rw [zpow_natCast,pw,hit]⟩
  constructor
  · intro h
    obtain ⟨n,_,hn⟩ := h.exists_pow_eq'
    rw [pw] at hn
    rw [←e.injective hn]
    exact (stable _ _).symm
  · intro h
    have g := goes x
    rw [h] at g
    exact g.symm.trans (goes y)

def fiber {D L : Type} (lab : D → L) (size : L → ℕ) (pos : D → ℕ) (place : L → ℕ → D)
    (back : ∀ d, pos d < size (lab d) ∧ place (lab d) (pos d) = d)
    (front : ∀ l i, i<size l → lab (place l i)=l ∧ pos (place l i)=i)
    (l : L) : Fin (size l) ≃ {d : D // lab d=l} where
  toFun i := ⟨place l i,(front l i i.isLt).1⟩
  invFun d := ⟨pos d, by simpa only [←d.property] using (back d.val).1⟩
  left_inv i := Fin.ext (front l i i.isLt).2
  right_inv d := Subtype.ext (by simpa only [← d.property] using (back d.val).2)

def fiberTransport {D A L : Type} (e : D ≃ A) (lab : D → L) (l : L) :
    {d : D // lab d=l} ≃ {a : A // lab (e.symm a)=l} where
  toFun d := ⟨e d,by simpa using d.property⟩
  invFun a := ⟨e.symm a,a.property⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)

def changePred {A : Type} {P Q : A → Prop} (h : ∀ a, P a ↔ Q a) :
    Subtype P ≃ Subtype Q where
  toFun a := ⟨a,(h a).mp a.property⟩
  invFun a := ⟨a,(h a).mpr a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def quotLabels {A L : Type} (R : A → A → Prop) (lab : A → L) (rep : L → A)
    (h : ∀ x y, R x y ↔ lab x=lab y) (hr : ∀ l, lab (rep l)=l) :
    Quot R ≃ L where
  toFun := Quot.lift lab (fun x y r => (h x y).mp r)
  invFun l := Quot.mk R (rep l)
  left_inv q := Quot.inductionOn q (fun x => Quot.sound ((h _ _).mpr (hr _)))
  right_inv := hr
end PccRacer
namespace PccRacer
abbrev V := Fin 208
abbrev D := Fin 780
abbrev F := Fin 184

def vn (n : ℕ) : V := ⟨n%208,Nat.mod_lt _ (by decide)⟩
def dn (n : ℕ) : D := ⟨n%780,Nat.mod_lt _ (by decide)⟩
def fnn (n : ℕ) : F := ⟨n%184,Nat.mod_lt _ (by decide)⟩
def src (d : D) := vn (srcN d)
def dst (d : D) := vn (dstN d)
def rev (d : D) := dn (revN d)
def rot (d : D) := dn (rotN d)
def prev (d : D) := dn (rinvN d)
def face (d : D) := fnn (faceN d)
def vsize (v : V) := degreeN v
def fsize (f : F) := sizeN f
def vpos (d : D) := localVN d
def fpos (d : D) := localFN d
def vplace (v : V) (i : ℕ) := dn (offsetVN v+i)
def fplace (f : F) (i : ℕ) := dn (faceDN (offsetFN f+i))
def parentD (v : V) := dn (parentDN v)
def fstep (d : D) := rot (rev d)
def pick (v w : V) := if dst (vplace v 0)=w then vplace v 0 else
  if dst (vplace v 1)=w then vplace v 1 else if dst (vplace v 2)=w then vplace v 2 else vplace v 3

set_option maxRecDepth 12000 in
theorem endpoints : ∀ d : D, src d ≠ dst d ∧ src (rev d)=dst d ∧ dst (rev d)=src d ∧ pick (src d) (dst d)=d := by decide +kernel
set_option maxRecDepth 12000 in
theorem permutations : ∀ d : D, prev (rot d)=d ∧ rot (prev d)=d ∧ src (rot d)=src d ∧ face (fstep d)=face d := by decide +kernel
set_option maxRecDepth 12000 in
theorem vback : ∀ d : D, vpos d<vsize (src d) ∧ vplace (src d) (vpos d)=d := by decide +kernel
set_option maxRecDepth 12000 in
theorem fback : ∀ d : D, fpos d<fsize (face d) ∧ fplace (face d) (fpos d)=d := by decide +kernel
set_option maxRecDepth 12000 in
theorem verts : ∀ v : V, 3≤vsize v ∧ ∀ i : Fin (vsize v), src (vplace v i)=v ∧ vpos (vplace v i)=i := by decide +kernel
set_option maxRecDepth 12000 in
theorem faces : ∀ f : F, 3≤fsize f ∧ ∀ i : Fin (fsize f), face (fplace f i)=f ∧ fpos (fplace f i)=i := by decide +kernel
set_option maxRecDepth 12000 in
theorem vhit : ∀ d : D, walkN rot (vplace (src d) 0) (vpos d)=d := by decide +kernel
set_option maxRecDepth 12000 in
theorem fhit : ∀ d : D, walkN fstep (fplace (face d) 0) (fpos d)=d := by decide +kernel
set_option maxRecDepth 12000 in
theorem parents : ∀ v : V, v ≠ 0 → dst (parentD v)=v ∧ src (parentD v)<v := by decide +kernel
set_option maxRecDepth 12000 in
theorem curve : ∀ v : V, (0 : ℚ) < 1-(vsize v : ℚ)/2 +
    ∑ i : Fin (vsize v), ((fsize (face (vplace v i)) : ℚ))⁻¹ := by decide +kernel

def G : SimpleGraph V where
  Adj v w := ∃ d : D, src d=v ∧ dst d=w
  symm := ⟨by
    rintro a b ⟨d,rfl,rfl⟩
    exact ⟨rev d,(endpoints d).2.1,(endpoints d).2.2.1⟩⟩
  loopless := ⟨by rintro v ⟨d,h1,h2⟩; exact (endpoints d).1 (h1.trans h2.symm)⟩

def E : D ≃ G.Dart where
  toFun d := ⟨(src d,dst d),⟨d,rfl,rfl⟩⟩
  invFun d := pick d.fst d.snd
  left_inv d := (endpoints d).2.2.2
  right_inv d := by
    apply SimpleGraph.Dart.ext
    obtain ⟨i,hs,ht⟩ := d.adj
    change (src (pick d.fst d.snd),dst (pick d.fst d.snd)) = d.toProd
    rw [←hs,←ht,(endpoints i).2.2.2,hs,ht]

instance : Finite G.Dart := Finite.of_equiv D E

theorem srcE (d : D) : (E d).fst = src d := rfl
theorem dstE (d : D) : (E d).snd = dst d := rfl
theorem srcS (d : G.Dart) : src (E.symm d) = d.fst := by rw [←srcE,E.apply_symm_apply]
theorem revE (d : D) : (E d).symm = E (rev d) := by
  apply SimpleGraph.Dart.ext
  change (dst d,src d) = (src (rev d),dst (rev d))
  rw [(endpoints d).2.1,(endpoints d).2.2.1]

def rotD : Equiv.Perm D := ⟨rot,prev,fun d => (permutations d).1,fun d => (permutations d).2.1⟩
def rotation : Equiv.Perm G.Dart := (E.symm.trans rotD).trans E

theorem action (d : D) : rotation (E d) = E (rot d) := by simp [rotation,rotD]
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
theorem faction (d : D) : faceSuccessor rotation (E d) = E (fstep d) := by
  change rotation (E d).symm = E (rot (rev d))
  rw [revE,action]

theorem vOrbit (a b : G.Dart) : rotation.SameCycle a b ↔ a.fst=b.fst := by
  obtain ⟨x,rfl⟩ := E.surjective a
  obtain ⟨y,rfl⟩ := E.surjective b
  exact orbit_labels rotation E rot src (fun v => vplace v 0) vpos action (fun d => (permutations d).2.2.1) vhit x y

theorem fOrbit (a b : G.Dart) : (faceSuccessor rotation).SameCycle a b ↔ face (E.symm a)=face (E.symm b) := by
  obtain ⟨x,rfl⟩ := E.surjective a
  obtain ⟨y,rfl⟩ := E.surjective b
  simp only [Equiv.symm_apply_apply]
  exact orbit_labels _ E fstep face (fun f => fplace f 0) fpos faction (fun d => (permutations d).2.2.2) fhit x y
end PccRacer
namespace PccRacer
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

def vFiber (v : V) := fiber src vsize vpos vplace vback
  (fun w i h => (verts w).2 ⟨i,h⟩) v

def fFiber (f : F) := fiber face fsize fpos fplace fback
  (fun w i h => (faces w).2 ⟨i,h⟩) f

def incident (v : V) : Fin (vsize v) ≃ {d : G.Dart // d.fst=v} :=
  ((vFiber v).trans (fiberTransport E src v)).trans
    (changePred (fun d => by rw [srcS]))

def neighbors (v : V) : {d : G.Dart // d.fst=v} ≃ G.neighborSet v where
  toFun d := ⟨d.val.snd,(congrArg (fun x : V => G.Adj x d.val.snd) d.property).mp d.val.adj⟩
  invFun w := ⟨⟨(v,w.val),w.property⟩,rfl⟩
  left_inv d := Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext d.property.symm rfl))
  right_inv _ := rfl

theorem degree_card (v : V) : Nat.card (G.neighborSet v)=vsize v := by
  rw [←Nat.card_congr ((incident v).trans (neighbors v)),Nat.card_fin]

theorem face_card (d : G.Dart) : faceSize rotation d = fsize (face (E.symm d)) := by
  let f := face (E.symm d)
  let e := ((fFiber f).trans (fiberTransport E face f)).trans
    (changePred (Q:=fun b => (faceSuccessor rotation).SameCycle d b)
      (fun b => (Eq.comm.trans (fOrbit d b).symm)))
  unfold faceSize
  rw [←Nat.card_congr e,Nat.card_fin]

theorem euler : 208 + Nat.card (Quot (faceSuccessor rotation).SameCycle) = Nat.card G.edgeSet+2 := by
  classical
  let e := quotLabels (faceSuccessor rotation).SameCycle (fun d => face (E.symm d))
    (fun f => E (fplace f 0)) fOrbit (fun f => by
      rw [Equiv.symm_apply_apply]
      exact ((faces f).2 ⟨0,by have := (faces f).1; omega⟩).1)
  have qcard := Nat.card_congr e
  have dcard : Fintype.card G.Dart = 780 := by simpa using Fintype.card_congr E.symm
  have ec := G.dart_card_eq_twice_card_edges
  rw [dcard,←G.card_edgeSet] at ec
  rw [qcard,Nat.card_fin,Nat.card_eq_fintype_card]
  omega

theorem connected : G.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0,?_⟩
  have reach (n : ℕ) (hn : n<208) : G.Reachable 0 (⟨n,hn⟩ : V) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      let v : V := ⟨n,hn⟩
      by_cases h : v=0
      · change G.Reachable 0 v
        rw [h]
      · have ⟨hd,lt⟩ := parents v h
        have edge : G.Adj (src (parentD v)) v := ⟨parentD v,rfl,hd⟩
        exact (ih _ lt (src (parentD v)).isLt).trans edge.reachable
  exact fun v => reach v.val v.isLt

theorem positive (v : V) : 0 < curvature rotation v := by
  classical
  unfold curvature
  rw [degree_card]
  have sm :
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst=v), (faceSize rotation d : ℚ)⁻¹) =
      ∑ d : {d : G.Dart // d.fst=v}, (faceSize rotation d.val : ℚ)⁻¹ := by
    exact Finset.sum_subtype _ (by simp) _
  rw [sm,← (incident v).sum_comp]
  have h (i : Fin (vsize v)) : ((incident v) i).val = E (vplace v i) := rfl
  simpa only [h,face_card,Equiv.symm_apply_apply] using (curve v)

end PccRacer
namespace PccRacer
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

def antiNeighbors (v : Fin 208) : Finset (Fin 208) :=
  Finset.univ.filter (fun w => v ≠ w ∧ ((w-v).val≤2 ∨ (v-w).val≤2))

set_option maxRecDepth 12000 in
theorem antiCheck : ∀ v : Fin 208, (antiNeighbors v).card=4 := by decide +kernel

theorem antiCard (v : Fin 208) : Nat.card ((antiprismGraph 104).neighborSet v)=4 := by
  classical
  have he : (antiprismGraph 104).neighborSet v = (↑(antiNeighbors v) : Set (Fin 208)) := by
    ext w
    simp [antiNeighbors,SimpleGraph.neighborSet,antiprismGraph,SimpleGraph.fromRel_adj]
  rw [he]
  change Nat.card (antiNeighbors v) = 4
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact antiCheck v

theorem topDeg : ∀ t : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree t = 1 := by decide +kernel

theorem prismCard (w : Fin 104 × Fin 2) :
    Nat.card (((SimpleGraph.cycleGraph 104).boxProd (⊤ : SimpleGraph (Fin 2))).neighborSet w)=3 := by
  classical
  rw [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree,SimpleGraph.degree_boxProd]
  have h : (SimpleGraph.cycleGraph 104).degree w.1=2 := SimpleGraph.cycleGraph_degree_three_le (n:=101)
  have h' := topDeg w.2
  omega

theorem exceptional (k : ℕ) (_ : 3≤k) :
    ¬ Nonempty (G ≃g (SimpleGraph.cycleGraph k).boxProd (⊤ : SimpleGraph (Fin 2))) ∧
    ¬ Nonempty (G ≃g antiprismGraph k) := by
  constructor
  · rintro ⟨e⟩
    have card := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_fin,Fintype.card_prod] at card
    obtain rfl : k=104 := by omega
    have hh := Nat.card_congr (e.mapNeighborSet (1 : V))
    rw [degree_card,prismCard,show vsize 1=4 by decide +kernel] at hh
    contradiction
  · rintro ⟨e⟩
    have card := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_fin] at card
    obtain rfl : k=104 := by omega
    have hh := Nat.card_congr (e.mapNeighborSet (0 : V))
    rw [degree_card,antiCard,show vsize 0=3 by decide +kernel] at hh
    contradiction

theorem pcc : IsPCC G := by
  refine ⟨connected,fun v => ?_,exceptional,rotation,vOrbit,euler,fun d => ?_,positive⟩
  · rw [degree_card]; exact (verts v).1
  · rw [face_card]; exact (faces _).1
end PccRacer
theorem OMA.solution : OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R1.H1 := ⟨PccRacer.G,PccRacer.pcc⟩
