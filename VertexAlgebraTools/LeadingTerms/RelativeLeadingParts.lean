module

public import VertexAlgebraTools.OperatorProducts.Basis
public import VertexAlgebraTools.OperatorProducts.ConformalWeights

/-!
# Leading parts with respect to a subalgebra of currents

Let `D` be a list of linear operator products that satisfies the Jacobi identity, and `V = Voa D`. Let the generators be
divided into the blocks `0, 1, 2, …` such that (`Blocks`)

* up to multiples of the vacuum, the bracket with a generator of the block `0` maps every block to itself. So the
  generators of the block `0` span a subalgebra `𝔤`;
* the brackets between two generators of the same block `k ≠ 0` are multiples of the vacuum. So the creation operators
  of this block supercommute.

Let `𝔫V` be the span of the vectors `a₍₋ₘ₎v`, where `a` belongs to the block `0`, `m ≥ 1` and `v ∈ V` (`blockZero`).
This file describes the quotient `V/𝔫V` and the action of the zero modes of `𝔤` on it. A block word is a word in the
creation operators of the blocks `1, 2, …` in which the blocks are in weakly increasing order (`IsBlockWord`). Let
`D'` be a list of free fields that satisfies skew-symmetry (`IsLie D'`), and let `t` be an injective map that replaces
the creation operators of the blocks `1, 2, …` by creation operators of `D'` of the same parity.

* `exists_leading`: there is a linear map `Λ : Voa D → Voa D'` with the kernel `𝔫V` that replaces the letters of every
  block word by means of `t`, and `V` is the sum of `𝔫V` and the span of the block words (`IsLeading`). We call `Λ v`
  the leading part of `v`.
* `IsLeading.zeroMode`: the leading part commutes with the zero modes of `𝔤`, if these act on the letters of `D'` as on
  the letters of `D`, and if the brackets of `𝔤` with the generators contain no multiples of the vacuum.
* `IsLeading.energy`: the leading part commutes with the energy operators, if `t` preserves the weights.

*Proof.* Choose a linear order of the creation operators in which the operators of a smaller block come first. The
ordered words are a basis of `V` (`basis`). Let `Λ` be the linear map that replaces the letters of the ordered words
without a letter of the block `0`, and that maps the other ordered words to zero. A word that begins with a letter of
the block `0` is a combination of ordered words that begin with such a letter, because `𝔤` is closed under the
bracket. So `Λ` vanishes on `𝔫V`. To bring a block word into the right order one has to exchange only letters of the
same block, and this produces only signs, in `V` and in `Voa D'`. So the rule for the ordered words holds for all
block words. The images of the ordered words without a letter of the block `0` are different ordered words in the
letters of `D'`, for a suitable order of these letters. So they are linearly independent, and the kernel of `Λ` is
`𝔫V`. A zero mode of `𝔤` replaces one letter of a block word at a time by letters of the same block, so it maps block
words to combinations of block words.

*Relation to symbols.* The leading terms with respect to a rank (`Symbols`) are defined for all operator products that
satisfy the Jacobi identity. There the order of the letters matters only up to terms of lower rank, and there is one map
for every rank. Here the condition on the blocks makes it possible to define one linear map `Λ` with an exact rule for
the block words. The two notions are combined in `LeadingTerms.RelativeRanks`.

*Source.* For enveloping algebras of Lie algebras compare section 1.1 and Theorem 1.3 of Calaque, Căldăraru and Tu,
arXiv:1010.0985.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools


namespace LinearOPE

/-! ### Orders of the letters -/

section Orders

variable {G G' : Type*}

/-- An injective map of creation operators is monotone for a suitable order of the letters in the image. -/
private theorem exists_order_of_injOn [LinearOrder (Letter G)] {t : Letter G → Letter G'} {S : Set (Letter G)}
    (ht : Set.InjOn t S) (hneg : ∀ x ∈ S, (ofLex (t x)).1 < 0) :
    ∃ _ : LinearOrder (Letter G'), CreationFirst G' ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → t x < t y := by
  classical
  -- the letter of `S` that is mapped to `z`, if there is one
  let s : Letter G' → WithTop (Letter G) := fun z =>
    if h : ∃ x ∈ S, t x = z then ((h.choose : Letter G) : WithTop _) else ⊤
  have hs : ∀ x ∈ S, s (t x) = x := fun x hx => by
    have h : ∃ x' ∈ S, t x' = t x := ⟨x, hx, rfl⟩
    exact (dite_eq_left h).trans (congrArg _ (ht h.choose_spec.1 hx h.choose_spec.2))
  obtain ⟨o, hc, ho⟩ := exists_creationFirst s
  exact ⟨o, hc, fun x hx y hy hxy => ho _ _ (hneg x hx) (hneg y hy) (by
    rw [hs x hx, hs y hy]; exact WithTop.coe_lt_coe.mpr hxy)⟩

end Orders

/-! ### Blocks -/

variable {R G G' : Type*} [CommRing R]

/-- **Blocks.** The function `kind` divides the generators of `D` into the blocks `0, 1, 2, …`. The bracket with a
generator of the block `0` preserves every block up to multiples of the vacuum, and the brackets inside of the other
blocks are multiples of the vacuum. The operator products `D'` are those of free fields. The map `t` replaces the
creation operators of the blocks `1, 2, …` by creation operators of `D'`. Here `a₍ₘ₎` is the pair `(a, m)`. -/
structure Blocks (D : LinearOPE R G) (D' : LinearOPE R G') (kind : G → ℕ) (t : G × ℤ → G' × ℤ) : Prop where
  /-- The bracket with a generator of the block `0` preserves every block, up to multiples of the vacuum. -/
  bracket : ∀ a b, kind a = 0 → ∀ c ∈ (D.lin a b).support, kind c = kind b
  /-- The brackets inside of the other blocks are multiples of the vacuum. -/
  abelian : ∀ a b, kind a = kind b → kind a ≠ 0 → D.lin a b = 0
  /-- The operator products of the generators of `D'` are multiples of the vacuum. -/
  free : ∀ a b, D'.lin a b = 0
  /-- The map of the operators preserves the parity. -/
  par : ∀ x, kind x.1 ≠ 0 → D'.par (t x).1 = D.par x.1
  /-- The map of the operators maps creation operators to creation operators. -/
  neg : ∀ x, x.2 < 0 → kind x.1 ≠ 0 → (t x).2 < 0
  /-- The map of the operators is injective. -/
  inj : Set.InjOn t {x | x.2 < 0 ∧ kind x.1 ≠ 0}

/-- A **block word** is a word in the creation operators of the blocks `1, 2, …` in which the blocks are in weakly
increasing order. -/
def IsBlockWord (kind : G → ℕ) (l : List (G × ℤ)) : Prop :=
  (∀ x ∈ l, x.2 < 0 ∧ kind x.1 ≠ 0) ∧ (l.map fun x => kind x.1).Pairwise (· ≤ ·)

/-- The span of the images of the creation operators of the block `0`. -/
def blockZero (D : LinearOPE R G) (kind : G → ℕ) : Submodule R D.Voa :=
  Submodule.span R {v | ∃ a m u, kind a = 0 ∧ m < 0 ∧ v = Voa.op D a m u}

variable {D : LinearOPE R G} {D' : LinearOPE R G'} {kind : G → ℕ} {t : G × ℤ → G' × ℤ}

/-- The map `Λ` replaces the letters of the block words by means of `t`, its kernel is the span of the images of the
creation operators of the block `0`, and this kernel and the block words span everything. -/
structure IsLeading (kind : G → ℕ) (t : G × ℤ → G' × ℤ) (Λ : D.Voa →ₗ[R] D'.Voa) : Prop where
  /-- The images of the block words. -/
  word : ∀ l, IsBlockWord kind l → Λ (Voa.word D l) = Voa.word D' (l.map t)
  /-- The kernel. -/
  ker : LinearMap.ker Λ = blockZero D kind
  /-- The kernel and the block words span everything. -/
  span : blockZero D kind ⊔ Submodule.span R {v | ∃ l, IsBlockWord kind l ∧ v = Voa.word D l} = ⊤

/-! ### Words of letters -/

section Letters

/-- The map `t` for letters. -/
private def tl (t : G × ℤ → G' × ℤ) (x : Letter G) : Letter G' :=
  letter (t ((ofLex x).2, (ofLex x).1)).1 (t ((ofLex x).2, (ofLex x).1)).2

variable [Algebra ℚ R] [LinearOrder (Letter G)] (h : IsLie D)

/-- The letters of a normal word are in weakly increasing order. -/
private theorem pairwise_of_isNormal {l : List (Letter G)} (hl : IsNormal h l) : l.Pairwise (· ≤ ·) :=
  List.isChain_iff_pairwise.mp (((isNormal_iff h l).mp hl).imp fun _ _ h => not_lt.mp fun h' => h (Or.inl h'))

variable [CreationFirst G]

open Classical in
variable (D' kind t) in
/-- The leading part, defined with the ordered words. -/
private def leading : D.Voa →ₗ[R] D'.Voa :=
  (basis h).constr R fun l => if ∀ x ∈ l.1, kind (ofLex x).2 ≠ 0 then lword D' (l.1.map (tl t)) else 0

/-- The image of an ordered word without a letter of the block `0`. -/
private theorem leading_normal {l : List (Letter G)} (h1 : ∀ x ∈ l, (ofLex x).1 < 0) (h2 : IsNormal h l)
    (hk : ∀ x ∈ l, kind (ofLex x).2 ≠ 0) : leading D' kind t h (lword D l) = lword D' (l.map (tl t)) := by
  rw [← basis_apply h ⟨l, h1, h2⟩]
  exact ((basis h).constr_basis R _ _).trans (ite_eq_left hk)

/-- The image of an ordered word with a letter of the block `0`. -/
private theorem leading_normal_zero {l : List (Letter G)} (h1 : ∀ x ∈ l, (ofLex x).1 < 0) (h2 : IsNormal h l)
    (hk : ∃ x ∈ l, kind (ofLex x).2 = 0) : leading D' kind t h (lword D l) = 0 := by
  rw [← basis_apply h ⟨l, h1, h2⟩]
  exact ((basis h).constr_basis R _ _).trans (ite_eq_right fun h3 => hk.elim fun x hx => h3 x hx.1 hx.2)

variable (hm : ∀ x y : Letter G, (ofLex x).1 < 0 → (ofLex y).1 < 0 → x ≤ y → kind (ofLex x).2 ≤ kind (ofLex y).2)
include hm

/-- The rule for the images of the ordered words holds for all words in which the blocks are in weakly increasing
order. -/
private theorem leading_lword (B : Blocks D D' kind t) (w : List (Letter G))
    (hw : (∀ x ∈ w, (ofLex x).1 < 0 ∧ kind (ofLex x).2 ≠ 0) ∧ (w.map fun x => kind (ofLex x).2).Pairwise (· ≤ ·)) :
    leading D' kind t h (lword D w) = lword D' (w.map (tl t)) := by
  refine eq_of_isNormal h _ (fun w => lword D' (w.map (tl t))) (X := fun w => (∀ x ∈ w, (ofLex x).1 < 0 ∧
    kind (ofLex x).2 ≠ 0) ∧ (w.map fun x => kind (ofLex x).2).Pairwise (· ≤ ·)) (fun w hw hn => leading_normal h
      (fun x hx => (hw.1 x hx).1) hn fun x hx => (hw.1 x hx).2) (fun p x y q hr hw _ => ?_) w hw
  -- two neighbouring letters `x ≥ y`; they belong to the same block, so that their bracket vanishes
  obtain ⟨hx, hkx⟩ := hw.1 x (by simp)
  obtain ⟨hy, hky⟩ := hw.1 y (by simp)
  have hxy : kind (ofLex x).2 = kind (ofLex y).2 := by
    refine le_antisymm ?_ (hm y x hy hx (hr.elim le_of_lt fun e => e.1.ge))
    have hs := hw.2
    rw [List.map_append, List.pairwise_append] at hs
    exact (List.pairwise_cons.mp hs.2.1).1 _ (by simp)
  have hbr : modeBr D x y = 0 := Prod.ext (by
    change Finsupp.mapDomain _ _ = _
    rw [B.abelian _ _ hxy hkx, Finsupp.mapDomain_zero]; rfl) (D.const_eq_zero_of_neg _ _ hx hy)
  have hbr' : modeBr D' (tl t x) (tl t y) = 0 := Prod.ext (by
    change Finsupp.mapDomain _ _ = _
    rw [B.free, Finsupp.mapDomain_zero]; rfl) (D'.const_eq_zero_of_neg _ _ (B.neg _ hx hkx) (B.neg _ hy hky))
  refine ⟨fun _ => ⟨fun z hz => hw.1 z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto), ?_⟩, ?_⟩
  · simpa [hxy] using hw.2
  · have e := lword_pair (D := D') (p.map (tl t)) (q.map (tl t)) (tl t x) (tl t y)
    rw [hbr', map_zero, add_zero] at e
    simp only [List.map_append, List.map_cons]
    rw [e, hbr, map_zero, map_zero, add_zero]
    exact congrArg (· • _) (congrArg₂ _ (B.par _ hkx) (B.par _ hky))

/-- The leading part vanishes on the images of the creation operators of the block `0`. -/
private theorem leading_op (hb : ∀ a b, kind a = 0 → ∀ c ∈ (D.lin a b).support, kind c = kind b) {a : G}
    (ha : kind a = 0) {m : ℤ} (hm' : m < 0) (v : D.Voa) : leading D' kind t h (Voa.op D a m v) = 0 := by
  -- the words of creation operators that begin with a letter of the block `0` are stable under the reductions
  have hst : h.modes.rules.Stable fun w => (∀ x ∈ w, (ofLex x).1 < 0) ∧ ∃ x q, w = x :: q ∧ kind (ofLex x).2 = 0 := by
    rintro p x y q u hr ⟨hw, z, q', e, hz⟩ hu
    have hx : (ofLex x).1 < 0 := hw x (by simp)
    have hy : (ofLex y).1 < 0 := hw y (by simp)
    obtain ⟨hu1, hu2⟩ := stable_neg h p x y q u hr ⟨hw, by simp⟩ hu
    refine ⟨hu1, ?_⟩
    rcases p with _ | ⟨z', p⟩
    · obtain ⟨rfl, -⟩ : x = z ∧ y :: q = q' := by simpa using e
      have hy0 : kind (ofLex y).2 = 0 := Nat.le_zero.mp (hz ▸ hm y x hy hx (hr.elim le_of_lt fun e => e.1.ge))
      rcases h.modes.mem_support_reduct hu with ⟨rfl, -⟩ | ⟨c, hc, rfl⟩ | ⟨-, hc⟩
      · exact ⟨y, x :: q, by simp, hy0⟩
      · classical
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
        exact ⟨letter d ((ofLex x).1 + (ofLex y).1), q, by simp, (hb _ _ hz d hd).trans hy0⟩
      · exact absurd (D.const_eq_zero_of_neg _ _ hx hy) hc
    · obtain ⟨rfl, -⟩ : z' = z ∧ _ = q' := by simpa using e
      exact ⟨z', p ++ u ++ q, by simp, hz⟩
  have hv : v ∈ Submodule.span R (Set.range fun l : NormalWord h => lword D l.1) := span_normalWord h Submodule.mem_top
  refine (Submodule.span_le (p := LinearMap.ker (leading D' kind t h ∘ₗ Voa.op D a m))).mpr ?_ hv
  rintro _ ⟨l, rfl⟩
  have h1 := h.modes.rules.mem_span_of_good (lword_good h) hst (letter a m :: l.1)
    ⟨List.forall_mem_cons.mpr ⟨hm', l.2.1⟩, _, _, rfl, ha⟩
  refine (Submodule.span_le (p := LinearMap.ker (leading D' kind t h))).mpr ?_ h1
  rintro _ ⟨_, ⟨⟨h2, x, q, rfl, hx⟩, h3⟩, rfl⟩
  exact leading_normal_zero h h2 h3 ⟨x, by simp, hx⟩

omit [CreationFirst G] in
/-- An ordered word of creation operators with a letter of the block `0` begins with such a letter. -/
private theorem lword_mem_blockZero {l : List (Letter G)} (h1 : ∀ x ∈ l, (ofLex x).1 < 0) (hl : IsNormal h l)
    (hk : ∃ x ∈ l, kind (ofLex x).2 = 0) : lword D l ∈ blockZero D kind := by
  obtain ⟨x, hx, hx0⟩ := hk
  rcases l with _ | ⟨y, w⟩
  · simp at hx
  · refine Submodule.subset_span ⟨(ofLex y).2, (ofLex y).1, lword D w, ?_, h1 y (by simp), rfl⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hx0
    · exact Nat.le_zero.mp (hx0 ▸ hm y x (h1 y (by simp)) (h1 x hx)
        ((List.pairwise_cons.mp (pairwise_of_isNormal h hl)).1 x hx'))

end Letters

/-! ### Existence of the leading part -/

section Main

/-- A map that is injective on a set is injective on the lists of elements of this set. -/
private theorem map_injOn {α β : Type*} {f : α → β} {s : Set α} (hf : Set.InjOn f s) :
    ∀ {l l' : List α}, (∀ x ∈ l, x ∈ s) → (∀ x ∈ l', x ∈ s) → l.map f = l'.map f → l = l'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: l, b :: l', h1, h2, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    rw [hf (h1 a (by simp)) (h2 b (by simp)) h.1, map_injOn hf (fun x hx => h1 x (by simp [hx]))
      (fun x hx => h2 x (by simp [hx])) h.2]

variable [Algebra ℚ R]

/-- **The leading part exists.** For generators that are divided into blocks there is a linear map
`Λ : Voa D → Voa D'` that replaces the letters of the block words by letters of `D'`, and whose kernel is the span of
the images of the creation operators of the block `0`. -/
theorem exists_leading (h : IsLie D) (h' : IsLie D') (B : Blocks D D' kind t) :
    ∃ Λ : D.Voa →ₗ[R] D'.Voa, IsLeading kind t Λ := by
  classical
  obtain ⟨_, _, ho⟩ := exists_creationFirst fun x : Letter G => kind (ofLex x).2
  have hm : ∀ x y : Letter G, (ofLex x).1 < 0 → (ofLex y).1 < 0 → x ≤ y → kind (ofLex x).2 ≤ kind (ofLex y).2 :=
    fun x y hx hy hxy => not_lt.mp fun h => not_lt.mpr hxy (ho y x hy hx h)
  let S : Set (Letter G) := {x | (ofLex x).1 < 0 ∧ kind (ofLex x).2 ≠ 0}
  have hinj : Set.InjOn (tl t) S := fun x hx y hy e => by
    have e1 : t ((ofLex x).2, (ofLex x).1) = t ((ofLex y).2, (ofLex y).1) :=
      Prod.ext (congrArg (fun z => (ofLex z).2) e) (congrArg (fun z => (ofLex z).1) e)
    have e2 : ((ofLex x).2, (ofLex x).1) = ((ofLex y).2, (ofLex y).1) := B.inj hx hy e1
    exact congrArg toLex (Prod.ext (congrArg Prod.snd e2) (congrArg Prod.fst e2) : ofLex x = ofLex y)
  obtain ⟨_, _, ht⟩ := exists_order_of_injOn hinj fun x hx => B.neg _ hx.1 hx.2
  have hN : ∀ v ∈ blockZero D kind, leading D' kind t h v = 0 := fun v hv => by
    refine (Submodule.span_le (p := LinearMap.ker (leading D' kind t h))).mpr ?_ hv
    rintro _ ⟨a, m, u, ha, hm', rfl⟩
    exact leading_op h hm B.bracket ha hm' u
  -- the ordered words without a letter of the block `0`, and the ordered words of `D'` that belong to them
  let W := {l : NormalWord h // ∀ x ∈ l.1, kind (ofLex x).2 ≠ 0}
  let ν : W → NormalWord h' := fun l => ⟨l.1.1.map (tl t), by
    refine ⟨fun y hy => ?_, (isNormal_iff h' _).mpr ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact B.neg _ (l.1.2.1 x hx) (l.2 x hx)
    · refine (List.isChain_map _).mpr (((isNormal_iff h _).mp l.1.2.2).imp_of_mem_imp fun x y hx hy hxy => ?_)
      rcases (not_lt.mp fun h => hxy (Or.inl h) : x ≤ y).lt_or_eq with h1 | rfl
      · have h2 := ht x ⟨l.1.2.1 x hx, l.2 x hx⟩ y ⟨l.1.2.1 y hy, l.2 y hy⟩ h1
        exact fun h3 => h3.elim (lt_asymm h2) fun h4 => h2.ne h4.1
      · have hp : D'.par (ofLex (tl t x)).2 = D.par (ofLex x).2 := B.par ((ofLex x).2, (ofLex x).1) (l.2 x hx)
        rw [hp]
        exact fun h3 => h3.elim (lt_irrefl _) fun h4 => hxy (Or.inr ⟨rfl, h4.2⟩)⟩
  have hν : Function.Injective ν := fun l l' e =>
    Subtype.ext (Subtype.ext (map_injOn hinj (fun x hx => ⟨l.1.2.1 x hx, l.2 x hx⟩)
      (fun x hx => ⟨l'.1.2.1 x hx, l'.2 x hx⟩) (congrArg Subtype.val e)))
  -- the map in the other direction
  let back : D'.Voa →ₗ[R] D.Voa := (basis h').constr R (Function.extend ν (fun l => lword D l.1.1) 0)
  set P := Submodule.span R {v | ∃ l, IsBlockWord kind l ∧ v = Voa.word D l} with hP
  have hback : ∀ v, v - back (leading D' kind t h v) ∈ blockZero D kind ∧ back (leading D' kind t h v) ∈ P := by
    intro v
    have hv : v ∈ Submodule.span R (Set.range fun l : NormalWord h => lword D l.1) :=
      span_normalWord h Submodule.mem_top
    refine (Submodule.span_le (p := (blockZero D kind).comap (LinearMap.id - back ∘ₗ leading D' kind t h) ⊓
      P.comap (back ∘ₗ leading D' kind t h))).mpr ?_ hv
    rintro _ ⟨⟨w, h1, h2⟩, rfl⟩
    change lword D w - back (leading D' kind t h (lword D w)) ∈ blockZero D kind ∧
      back (leading D' kind t h (lword D w)) ∈ P
    by_cases hw : ∀ x ∈ w, kind (ofLex x).2 ≠ 0
    · have e : back (lword D' (w.map (tl t))) = lword D w := by
        have e1 := (basis h').constr_basis R (Function.extend ν (fun l => lword D l.1.1) 0) (ν ⟨⟨w, h1, h2⟩, hw⟩)
        rw [basis_apply, hν.extend_apply] at e1
        exact e1
      rw [leading_normal h h1 h2 hw, e, sub_self]
      refine ⟨zero_mem _, Submodule.subset_span ⟨_, ⟨?_, ?_⟩, lword_eq_word w⟩⟩
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact ⟨h1 x hx, hw x hx⟩
      · rw [List.map_map, List.pairwise_map]
        exact (pairwise_of_isNormal h h2).imp_of_mem fun hx hy hxy => hm _ _ (h1 _ hx) (h1 _ hy) hxy
    · push Not at hw
      rw [leading_normal_zero h h1 h2 hw, map_zero, sub_zero]
      exact ⟨lword_mem_blockZero h hm h1 h2 hw, zero_mem _⟩
  refine ⟨leading D' kind t h, fun l hl => ?_, le_antisymm (fun v hv => ?_) hN, eq_top_iff.mpr fun v _ => ?_⟩
  · rw [word_eq_lword, leading_lword h hm B, word_eq_lword, List.map_map, List.map_map]
    · rfl
    · refine ⟨fun y hy => ?_, by rw [List.map_map]; exact hl.2⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hl.1 x hx
  · have h1 := (hback v).1
    rwa [show leading D' kind t h v = 0 from hv, map_zero, sub_zero] at h1
  · rw [← sub_add_cancel v (back (leading D' kind t h v))]
    exact Submodule.add_mem_sup (hback v).1 (hback v).2

end Main

/-! ### Properties of the leading part -/

/-- A linear combination of pairs is the pair of the linear combinations of the components. -/
theorem linComb_prod {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : G → M) (g : G → N)
    (l : G →₀ R) : Finsupp.linearCombination R (fun c => (f c, g c)) l =
      (Finsupp.linearCombination R f l, Finsupp.linearCombination R g l) :=
  Prod.ext (map_linComb (LinearMap.fst R M N) _ _) (map_linComb (LinearMap.snd R M N) _ _)

namespace IsLeading

variable {Λ : D.Voa →ₗ[R] D'.Voa} (hΛ : IsLeading kind t Λ)
include hΛ

/-- A subspace that contains the images of the creation operators of the block `0` and the block words is everything. -/
private theorem eq_top {S : Submodule R D.Voa} (h0 : blockZero D kind ≤ S)
    (hS : ∀ l, IsBlockWord kind l → Voa.word D l ∈ S) : S = ⊤ := by
  rw [eq_top_iff, ← hΛ.span]
  refine sup_le h0 (Submodule.span_le.mpr ?_)
  rintro _ ⟨l, hl, rfl⟩
  exact hS l hl

/-- The leading parts are combinations of the images of the block words. -/
theorem mem {S : Submodule R D'.Voa} (hS : ∀ l, IsBlockWord kind l → Voa.word D' (l.map t) ∈ S) (v : D.Voa) :
    Λ v ∈ S := by
  have h : S.comap Λ = ⊤ := hΛ.eq_top (fun v hv => by
    rw [Submodule.mem_comap, show Λ v = 0 from (hΛ.ker ▸ hv : v ∈ LinearMap.ker Λ)]
    exact zero_mem _) fun l hl => by
    rw [Submodule.mem_comap, hΛ.word l hl]
    exact hS l hl
  exact (h ▸ Submodule.mem_top : v ∈ S.comap Λ)

/-- **The leading part preserves the weights**, if the map of the letters preserves the weights. -/
theorem energy (w : Weight D) (w' : Weight D')
    (hw : ∀ x : G × ℤ, x.2 < 0 → kind x.1 ≠ 0 → w'.deg (t x).1 (t x).2 = w.deg x.1 x.2) (v : D.Voa) :
    Λ (w.energy v) = w'.energy (Λ v) := by
  have hN : ∀ v ∈ blockZero D kind, w.energy v ∈ blockZero D kind := fun v hv => by
    refine (Submodule.span_le (p := (blockZero D kind).comap w.energy)).mpr ?_ hv
    rintro _ ⟨a, m, u, ha, hm, rfl⟩
    change w.energy (Voa.op D a m u) ∈ blockZero D kind
    rw [w.energy_op]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, m, u, ha, hm, rfl⟩))
      (Submodule.subset_span ⟨a, m, _, ha, hm, rfl⟩)
  have h0 : ∀ v ∈ blockZero D kind, Λ v = 0 := fun v hv => (hΛ.ker ▸ hv : v ∈ LinearMap.ker Λ)
  have h : LinearMap.eqLocus (Λ ∘ₗ w.energy) (w'.energy ∘ₗ Λ) = ⊤ := hΛ.eq_top (fun v hv => by
    change Λ (w.energy v) = w'.energy (Λ v)
    rw [h0 _ (hN v hv), h0 v hv, map_zero]) fun l hl => by
    change Λ (w.energy (Voa.word D l)) = w'.energy (Λ (Voa.word D l))
    rw [w.energy_word, map_smul, hΛ.word l hl, w'.energy_word]
    congr 2
    rw [wordDeg, wordDeg, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun x hx => (hw x (hl.1 x hx).1 (hl.1 x hx).2).symm)
  exact LinearMap.mem_eqLocus.mp (h ▸ Submodule.mem_top)

/-- **The leading part commutes with the zero modes of the block `0`.** Let `a` be a generator of the block `0` whose
products `a₍₀₎b` with the generators `b` have no vacuum part. Let `T` be an operator on `Voa D'` that annihilates the
vacuum and has the same commutators with the letters `t(b₍ₘ₎)` as `a₍₀₎` has with `b₍ₘ₎`. Then `Λ(a₍₀₎v) = T(Λv)`. -/
theorem zeroMode (B : Blocks D D' kind t) {a : G} (ha : kind a = 0) (hs : ∀ b, D.simple a b = 0)
    {T : Module.End R D'.Voa} (hT0 : T (Voa.vac D') = 0)
    (hT : ∀ (b : G) (m : ℤ) (v : D'.Voa), m < 0 → kind b ≠ 0 →
      T (Voa.op D' (t (b, m)).1 (t (b, m)).2 v) = D.sg a b • Voa.op D' (t (b, m)).1 (t (b, m)).2 (T v) +
        Finsupp.linearCombination R (fun c => Voa.op D' (t (c, m)).1 (t (c, m)).2 v) (D.lin a b))
    (v : D.Voa) : Λ (Voa.op D a 0 v) = T (Λ v) := by
  have hc : ∀ (b : G) (m : ℤ) (v : D.Voa), Voa.op D a 0 (Voa.op D b m v) = D.sg a b • Voa.op D b m (Voa.op D a 0 v) +
      Finsupp.linearCombination R (fun c => Voa.op D c m v) (D.lin a b) := fun b m v => by
    have e := Voa.op_op D a b 0 m v
    simp only [zero_add, show D.const a b 0 m = 0 by simp [LinearOPE.const, hs], zero_smul, add_zero] at e
    exact e
  have h0 : ∀ v ∈ blockZero D kind, Λ v = 0 := fun v hv => (hΛ.ker ▸ hv : v ∈ LinearMap.ker Λ)
  have h : LinearMap.eqLocus (Λ ∘ₗ Voa.op D a 0) (T ∘ₗ Λ) = ⊤ := by
    refine hΛ.eq_top (fun v hv => ?_) fun l hl => ?_
    · change Λ (Voa.op D a 0 v) = T (Λ v)
      rw [h0 v hv, map_zero]
      refine h0 _ ((Submodule.span_le (p := (blockZero D kind).comap (Voa.op D a 0))).mpr ?_ hv)
      rintro _ ⟨b, m, u, hb, hm, rfl⟩
      change Voa.op D a 0 (Voa.op D b m u) ∈ blockZero D kind
      rw [hc, Finsupp.linearCombination_apply]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, m, _, hb, hm, rfl⟩))
        (Submodule.finsuppSum_mem _ _ _ _ fun c hc => Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨c, m, u, (B.bracket a b ha c (Finsupp.mem_support_iff.mpr hc)).trans hb, hm, rfl⟩))
    · -- the pairs of a word and its image, for the words with a given list of blocks
      let V : List ℕ → Submodule R (D.Voa × D'.Voa) := fun κ => Submodule.span R {v | ∃ w : List (G × ℤ),
        (∀ x ∈ w, x.2 < 0) ∧ (w.map fun x => kind x.1) = κ ∧ v = (Voa.word D w, Voa.word D' (w.map t))}
      have hV : ∀ (x : G × ℤ) (κ : List ℕ), x.2 < 0 → ∀ v ∈ V κ,
          (Voa.op D x.1 x.2 v.1, Voa.op D' (t x).1 (t x).2 v.2) ∈ V (kind x.1 :: κ) := by
        intro x κ hx v hv
        refine (Submodule.span_le (p := (V (kind x.1 :: κ)).comap
          ((Voa.op D x.1 x.2).prodMap (Voa.op D' (t x).1 (t x).2) : D.Voa × D'.Voa →ₗ[R] _))).mpr ?_ hv
        rintro _ ⟨w, hw, rfl, rfl⟩
        exact Submodule.subset_span ⟨x :: w, List.forall_mem_cons.mpr ⟨hx, hw⟩, rfl, rfl⟩
      -- the pair of operators `a₍₀₎`, `T` replaces one letter by letters of the same block
      have key : ∀ w : List (G × ℤ), (∀ x ∈ w, x.2 < 0 ∧ kind x.1 ≠ 0) →
          (Voa.op D a 0 (Voa.word D w), T (Voa.word D' (w.map t))) ∈ V (w.map fun x => kind x.1) := by
        intro w
        induction w with
        | nil =>
          intro _
          rw [show (Voa.op D a 0 (Voa.word D []), T (Voa.word D' ([].map t))) = 0 from
            Prod.ext (Voa.op_vac D a le_rfl) hT0]
          exact zero_mem _
        | cons x w ih =>
          intro hw
          have hx := hw x (by simp)
          have hw' : ∀ y ∈ w, y.2 < 0 ∧ kind y.1 ≠ 0 := fun y hy => hw y (by simp [hy])
          have h2 : Finsupp.linearCombination R (fun c => (Voa.op D c x.2 (Voa.word D w),
              Voa.op D' (t (c, x.2)).1 (t (c, x.2)).2 (Voa.word D' (w.map t)))) (D.lin a x.1) ∈
                V ((x :: w).map fun x => kind x.1) := by
            rw [Finsupp.linearCombination_apply]
            refine Submodule.finsuppSum_mem _ _ _ _ fun c hc => Submodule.smul_mem _ _ (Submodule.subset_span
              ⟨(c, x.2) :: w, List.forall_mem_cons.mpr ⟨hx.1, fun y hy => (hw' y hy).1⟩, ?_, rfl⟩)
            rw [List.map_cons, List.map_cons]
            exact congrArg (· :: _) (B.bracket a _ ha c (Finsupp.mem_support_iff.mpr hc))
          have h3 := add_mem (Submodule.smul_mem _ (D.sg a x.1) (hV x _ hx.1 _ (ih hw'))) h2
          rw [linComb_prod, Prod.smul_mk, Prod.mk_add_mk, ← hc, ← hT x.1 x.2 _ hx.1 hx.2] at h3
          exact h3
      change Λ (Voa.op D a 0 (Voa.word D l)) = T (Λ (Voa.word D l))
      rw [hΛ.word l hl]
      refine LinearMap.mem_eqLocus.mp ((Submodule.span_le (p := LinearMap.eqLocus (Λ ∘ₗ LinearMap.fst R D.Voa D'.Voa)
        (LinearMap.snd R D.Voa D'.Voa))).mpr ?_ (key l hl.1))
      rintro _ ⟨w, h3, h4, rfl⟩
      refine hΛ.word w ⟨fun x hx => ⟨h3 x hx, fun h5 => ?_⟩, h4 ▸ hl.2⟩
      obtain ⟨y, hy, e⟩ := List.mem_map.mp (h4 ▸ List.mem_map_of_mem hx : kind x.1 ∈ l.map fun x => kind x.1)
      exact (hl.1 y hy).2 (e.trans h5)
  exact LinearMap.mem_eqLocus.mp (h ▸ Submodule.mem_top)

end IsLeading

end LinearOPE

end VertexAlgebraTools
