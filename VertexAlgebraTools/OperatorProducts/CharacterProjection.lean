module

public import VertexAlgebraTools.OperatorProducts.Basis

import Mathlib.Tactic.Ring

/-!
# The projection along a subalgebra with a linear functional

Let `D` be a list of linear operator products that satisfies the Jacobi identity, for example the operator products of
the currents of a Lie superalgebra `𝔤`. Let the generators be divided into two parts, such that each part spans a
subalgebra, `𝔤 = 𝔫 ⊕ 𝔭`, and let `D'` be the list of the operator products of the generators in `𝔭` (`IsSplitting`). The
double poles do not matter here. Let `χ` be a linear functional on `𝔫` that vanishes on the odd generators.

`exists_projection`: there is a linear map `π : Voa D → Voa D'` with the following properties.

* For every generator `a` of `𝔫` and every vector `v` one has `π(a₍₋₁₎v) = χ(a) π(v)`, and `π(a₍₋ₘ₎v) = 0` for `m ≥ 2`.
* A word `b₁₍₋ₘ₁₎ b₂₍₋ₘ₂₎ ⋯ |0⟩` in the creation operators of `𝔭` is mapped to the same word in `Voa D'`.

So `Voa D` is the direct sum of the span of the words in `𝔭` and of the span of the vectors `a₍₋₁₎v - χ(a)v` and
`a₍₋ₘ₎v`, `m ≥ 2`, `a ∈ 𝔫`. For example, `𝔫` can be a nilpotent subalgebra, and `χ` a character of `𝔫`.

*Proof.* Choose a linear order of the creation operators in which those of `𝔫` come first. By the theorem of Poincaré,
Birkhoff and Witt the ordered words are a basis of `Voa D`. Define `π` on this basis by the two rules. They hold then
for every word in which the letters of `𝔫` stand to the left of those of `𝔭`, but which is not ordered otherwise
(`projection_lword`): to bring such a word into the right order one has to exchange only letters of the same part, and
the rules are compatible with these exchanges. For two letters of `𝔭` this is clear. The bracket of two creation
operators of `𝔫` is a combination of operators `a₍₋ₘ₎` with `m ≥ 2`, to which the rule associates the number zero, and
numbers commute. For the first statement of the theorem it is enough to consider ordered words `v`, and `a₍₋ₘ₎v` is
then a word of this kind.

*Sources.* For enveloping algebras of Lie algebras this is the projection along `U(𝔤) = U(𝔭) ⊕ U(𝔤)I_χ` in equation
(8.1) of Brundan and Kleshchev, arXiv:math/0407012; for Poisson vertex algebras see equation (3.8) of De Sole, Kac and
Valeri, arXiv:1207.6286.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools


namespace LinearOPE

variable {R G G' : Type*} [CommRing R]

/-- **A splitting of the generators into two parts.** The generators of `D'` are identified with some of the generators
of `D` by the injective map `τ`. The generators of `D'` span a subalgebra, with the brackets of `D'`, and the other
generators of `D` span a subalgebra, too. The numbers `χ a` are the values of a linear functional that vanishes on the
odd generators. (Only the values for the generators that do not belong to `D'` are used.) -/
structure IsSplitting (D : LinearOPE R G) (D' : LinearOPE R G') (τ : G' → G) (χ : G → R) : Prop where
  /-- Different generators of `D'` are different generators of `D`. -/
  inj : Function.Injective τ
  /-- The parities agree. -/
  par : ∀ a, D.par (τ a) = D'.par a
  /-- The generators of `D'` span a subalgebra. -/
  lin : ∀ a b, D.lin (τ a) (τ b) = (D'.lin a b).mapDomain τ
  /-- The other generators span a subalgebra, too. -/
  closed : ∀ a b, a ∉ Set.range τ → b ∉ Set.range τ → ∀ c ∈ (D.lin a b).support, c ∉ Set.range τ
  /-- The numbers `χ` are zero on the odd generators. -/
  even : ∀ a, χ a ≠ 0 → D.par a = Parity.even

variable {D : LinearOPE R G} {D' : LinearOPE R G'} {τ : G' → G} {χ : G → R}

section Action

open Classical in
variable (D' τ χ) in
/-- The operator on `Voa D'` that belongs to the letter `a₍ₘ₎`: for a generator `a` of `D'` it is the mode `a₍ₘ₎`, and
for the other generators it is a number. -/
private def act (a : G) (m : ℤ) : Module.End R D'.Voa :=
  Function.extend τ (fun a => Voa.op D' a m) (fun a => (if m = -1 then χ a else 0) • LinearMap.id) a

variable (D' τ χ) in
/-- The operator on `Voa D'` that belongs to a word. -/
private def actWord (l : List (Letter G)) : Module.End R D'.Voa :=
  (l.map fun x => act D' τ χ (ofLex x).2 (ofLex x).1).prod

variable (S : IsSplitting D D' τ χ)
include S

private theorem act_range (a : G') (m : ℤ) : act D' τ χ (τ a) m = Voa.op D' a m := S.inj.extend_apply _ _ a

omit S in
private theorem act_of_notMem {a : G} (ha : a ∉ Set.range τ) (m : ℤ) (v : D'.Voa) :
    act D' τ χ a m v = (if m = -1 then χ a else 0) • v := by
  rw [act, Function.extend_apply' _ _ _ ha]; rfl

/-- The operators satisfy the commutation relations for two creation operators that belong to the same part. -/
private theorem act_comm {a b : G} {m n : ℤ} (hm : m < 0) (hn : n < 0) (hab : a ∈ Set.range τ ↔ b ∈ Set.range τ)
    (v : D'.Voa) : act D' τ χ a m (act D' τ χ b n v) = D.sg a b • act D' τ χ b n (act D' τ χ a m v) +
      Finsupp.linearCombination R (fun c => act D' τ χ c (m + n) v) (D.lin a b) := by
  by_cases ha : a ∈ Set.range τ
  · obtain ⟨b, rfl⟩ := hab.mp ha
    obtain ⟨a, rfl⟩ := ha
    rw [act_range S, act_range S, Voa.op_op, D'.const_eq_zero_of_neg _ _ hm hn, zero_smul, add_zero, S.lin,
      Finsupp.linearCombination_mapDomain, sg, S.par, S.par]
    exact congrArg (_ + ·) (congrArg (fun f => Finsupp.linearCombination R f (D'.lin a b))
      (funext fun c => (congrArg (fun f : Module.End R D'.Voa => f v) (act_range S c (m + n))).symm))
  · have hb : b ∉ Set.range τ := fun h => ha (hab.mpr h)
    have h1 : Finsupp.linearCombination R (fun c => act D' τ χ c (m + n) v) (D.lin a b) = 0 := by
      rw [Finsupp.linearCombination_apply]
      refine Finset.sum_eq_zero fun c hc => ?_
      dsimp only
      rw [act_of_notMem (S.closed a b ha hb c hc), ite_eq_right (by omega), zero_smul, smul_zero]
    rw [h1, add_zero, act_of_notMem hb, act_of_notMem ha, act_of_notMem hb, act_of_notMem ha, smul_smul, smul_smul,
      smul_smul]
    congr 1
    by_cases h2 : D.sg a b = 1
    · rw [h2]; ring
    · -- the sign is not one only if both generators are odd
      have h3 : χ a = 0 := by
        by_contra h3
        exact h2 (by rw [sg, S.even a h3, Parity.koszulSign_even_left])
      rw [h3]; simp

end Action

/-! ### The projection -/

section Projection

/-- The words of creation operators in which the generators that do not belong to `D'` come first. -/
private def Sorted (τ : G' → G) (l : List (Letter G)) : Prop := (∀ x ∈ l, (ofLex x).1 < 0) ∧
  l.Pairwise fun x y => (ofLex x).2 ∈ Set.range τ → (ofLex y).2 ∈ Set.range τ

variable [Algebra ℚ R] [LinearOrder (Letter G)] [CreationFirst G] (h : IsLie D)

variable (D' τ χ) in
/-- The projection, defined with the ordered words. -/
private def projection : D.Voa →ₗ[R] D'.Voa := (basis h).constr R fun l => actWord D' τ χ l.1 (Voa.vac D')

/-- The rule for the images of the ordered words holds for all sorted words. -/
private theorem projection_lword (S : IsSplitting D D' τ χ)
    (ho : ∀ x y : Letter G, (ofLex x).1 < 0 → (ofLex y).1 < 0 → (ofLex x).2 ∉ Set.range τ →
      (ofLex y).2 ∈ Set.range τ → x < y) (w : List (Letter G)) (hw : Sorted τ w) :
    projection D' τ χ h (lword D w) = actWord D' τ χ w (Voa.vac D') := by
  refine eq_of_isNormal h _ (fun w => actWord D' τ χ w (Voa.vac D')) (X := Sorted τ) (fun w hw hn => ?_)
    (fun p x y q hr hw ih => ?_) w hw
  · rw [← basis_apply h ⟨w, hw.1, hn⟩]
    exact (basis h).constr_basis R _ _
  obtain ⟨hw1, hw2⟩ := hw
  have hx := hw1 x (by simp)
  have hy := hw1 y (by simp)
  rw [List.pairwise_append, List.pairwise_cons, List.pairwise_cons] at hw2
  obtain ⟨hp, ⟨hxq, hyq, hq⟩, hpq⟩ := hw2
  -- the two letters belong to the same part
  have hxy : (ofLex x).2 ∈ Set.range τ ↔ (ofLex y).2 ∈ Set.range τ := by
    refine ⟨hxq y (by simp), fun hy' => ?_⟩
    by_contra hx'
    have h1 := ho x y hx hy hx' hy'
    exact hr.elim (lt_asymm h1) fun e => h1.ne e.1
  refine ⟨fun _ => ⟨fun z hz => hw1 z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto), ?_⟩, ?_⟩
  · rw [List.pairwise_append, List.pairwise_cons, List.pairwise_cons]
    refine ⟨hp, ⟨fun z hz h1 => ?_, fun z hz h1 => hxq z (by simp [hz]) h1, hq⟩, fun a ha b hb h1 =>
      hpq a ha b (by simp only [List.mem_cons] at hb ⊢; tauto) h1⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hxy.mpr h1
    · exact hyq z hz h1
  · rw [LieData.put_apply, modeBr, Finsupp.linearCombination_mapDomain, D.const_eq_zero_of_neg _ _ hx hy, zero_smul,
      add_zero, map_linComb]
    simp only [actWord, List.map_append, List.map_cons, List.prod_append, List.prod_cons, mul_apply_eq_comp]
    rw [act_comm S hx hy hxy, map_add, map_smul, map_linComb]
    refine congrArg₂ (· + ·) rfl ?_
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun c hc' => congrArg (_ • ·) ?_
    -- the generators in the bracket of the two letters belong to the same part, too
    have hc : c ∈ Set.range τ ↔ (ofLex x).2 ∈ Set.range τ := by
      classical
      by_cases hx' : (ofLex x).2 ∈ Set.range τ
      · obtain ⟨b, hb⟩ := hxy.mp hx'
        obtain ⟨a, ha⟩ := hx'
        rw [← ha, ← hb, S.lin] at hc'
        obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc')
        exact iff_of_true ⟨d, rfl⟩ ⟨a, ha⟩
      · exact iff_of_false (S.closed _ _ hx' (fun h => hx' (hxy.mpr h)) c hc') hx'
    refine Eq.trans ?_ (ih (p ++ letter c ((ofLex x).1 + (ofLex y).1) :: q) ⟨fun z hz => ?_, ?_⟩ (by simp)).symm
    · simp only [actWord, List.map_append, List.map_cons, List.prod_append, List.prod_cons, mul_apply_eq_comp]
      rfl
    · rcases (by simpa [or_left_comm] using hz : z = letter c _ ∨ z ∈ p ∨ z ∈ q) with rfl | hz
      · exact add_neg hx hy
      · exact hw1 z (by simp only [List.mem_append, List.mem_cons]; tauto)
    · rw [List.pairwise_append, List.pairwise_cons]
      refine ⟨hp, ⟨fun z hz h1 => hxq z (by simp [hz]) (hc.mp h1), hq⟩, fun a ha b hb h1 => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hc.mpr (hpq a ha x (by simp) h1)
      · exact hpq a ha b (by simp [hb]) h1

end Projection

/-- **The projection along a subalgebra with a linear functional.** Let the generators of `D` be divided into the
generators of `D'` and the other ones, such that both parts span a subalgebra. There is a linear map `π` from `Voa D` to
`Voa D'` with `π(a₍ₘ₎v) = χ(a) π(v)` for `m = -1` and `π(a₍ₘ₎v) = 0` for `m ≤ -2`, for every generator `a` that does not
belong to `D'` and every vector `v`. It maps the words in the creation operators of `D'` to the same words. -/
theorem exists_projection [Algebra ℚ R] (h : IsLie D) (S : IsSplitting D D' τ χ) : ∃ π : D.Voa →ₗ[R] D'.Voa,
    (∀ a, a ∉ Set.range τ → ∀ (m : ℤ) (v : D.Voa), m < 0 →
      π (Voa.op D a m v) = (if m = -1 then χ a else 0) • π v) ∧
    ∀ l : List (G' × ℤ), (∀ x ∈ l, x.2 < 0) → π (Voa.word D (l.map fun x => (τ x.1, x.2))) = Voa.word D' l := by
  classical
  -- an order in which the creation operators of the generators that do not belong to `D'` come first
  obtain ⟨_, _, ho'⟩ := exists_creationFirst fun x : Letter G => decide ((ofLex x).2 ∈ Set.range τ)
  have ho : ∀ x y : Letter G, (ofLex x).1 < 0 → (ofLex y).1 < 0 → (ofLex x).2 ∉ Set.range τ →
      (ofLex y).2 ∈ Set.range τ → x < y := fun x y hx hy h1 h2 => ho' x y hx hy (by
    rw [decide_eq_false h1, decide_eq_true h2]; exact Bool.false_lt_true)
  have hπ := projection_lword h S ho
  refine ⟨projection D' τ χ h, fun a ha m v hm => ?_, fun l hl => ?_⟩
  · -- the two sides are linear in `v`, and agree on the ordered words
    have hv : v ∈ Submodule.span R (Set.range fun l : NormalWord h => lword D l.1) :=
      span_normalWord h Submodule.mem_top
    refine LinearMap.mem_eqLocus.mp ((Submodule.span_le (p := LinearMap.eqLocus (projection D' τ χ h ∘ₗ Voa.op D a m)
      ((if m = -1 then χ a else 0) • projection D' τ χ h))).mpr ?_ hv)
    rintro _ ⟨⟨l, h1, h2⟩, rfl⟩
    have h3 : Sorted τ l := by
      refine ⟨h1, (List.isChain_iff_pairwise.mp (((isNormal_iff h l).mp h2).imp fun x y hxy =>
        (not_lt.mp fun h' => hxy (Or.inl h') : x ≤ y))).imp_of_mem fun hx hy hxy hx' => ?_⟩
      by_contra hy'
      exact not_lt.mpr hxy (ho _ _ (h1 _ hy) (h1 _ hx) hy' hx')
    change projection D' τ χ h (lword D (letter a m :: l)) =
      (if m = -1 then χ a else 0) • projection D' τ χ h (lword D l)
    rw [hπ l h3, hπ (letter a m :: l) ⟨List.forall_mem_cons.mpr ⟨hm, h1⟩,
      List.pairwise_cons.mpr ⟨fun _ _ h4 => absurd h4 ha, h3.2⟩⟩, ← act_of_notMem ha]
    simp only [actWord, List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rfl
  · have h1 : ∀ l : List (G' × ℤ), Voa.word D (l.map fun x => (τ x.1, x.2)) =
        lword D (l.map fun x => letter (τ x.1) x.2) := fun l => by
      induction l with
      | nil => rfl
      | cons x l ih => rw [List.map_cons, Voa.word_cons, ih]; rfl
    have h2 : ∀ l : List (G' × ℤ), actWord D' τ χ (l.map fun x => letter (τ x.1) x.2) (Voa.vac D') = Voa.word D' l :=
      fun l => by
        induction l with
        | nil => rfl
        | cons x l ih =>
          rw [Voa.word_cons, ← ih, ← act_range S]
          simp only [actWord, List.map_cons, List.prod_cons, mul_apply_eq_comp]
          rfl
    rw [h1, hπ, h2]
    refine ⟨fun y hy => ?_, List.pairwise_map.mpr (List.pairwise_of_forall fun x y _ => ⟨y.1, rfl⟩)⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact hl x hx

end LinearOPE

end VertexAlgebraTools
