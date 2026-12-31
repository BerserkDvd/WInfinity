module

public import VertexAlgebraTools.Representations.SymmetricPowerType

import VertexAlgebraTools.Representations.ContravariantTypes

/-!
# The representations of covariant type occur in the tensor powers of the defining representation

* `exists_isCovariant_tensorPower`: **for every Young diagram `l` in the hook the tensor power `V^(⊗ n)` of the defining
  representation, where `n` is the number of the cells of `l`, has a subrepresentation of covariant type `l`.** So every
  representation of covariant type `l` is a subrepresentation of `V^(⊗ n)`, up to a shift of the parities
  (`IsCovariant.exists_hom_tensorPower`).
* `exists_isContravariant_tensorPower`, `IsContravariant.exists_hom_tensorPower`: the same statements for contravariant
  types and the tensor powers of the dual `V^*` of the defining representation. The field has characteristic zero.
* `tensorPower_add`: the tensor product of two tensor powers is a tensor power.

*Proof.* The multiplication `V ⊗ Sym^k(V) → Sym^{k+1}(V)`, `e_a ⊗ u ↦ e_a u`, commutes with the matrix units, and it is
surjective. By complete reducibility `Sym^{k+1}(V)` is also a subrepresentation of `V ⊗ Sym^k(V)`. So the symmetric
powers are subrepresentations of the tensor powers. The exterior powers are the symmetric powers for the opposite
parities, and the tensor powers for the opposite parities are isomorphic to the tensor powers of `V`. Now one proves by
induction on the number of the cells that `V^(⊗ n)` contains a highest vector whose weight is the reading of `l` along a
suitable order. Without a suitable set of cells the diagram `l` becomes a smaller diagram `l'` (`exists_diagramStrip`),
and the product of a highest vector for `l'` and of a highest vector of a symmetric or exterior power
(`exists_isHighest_diagramStrip`) is a highest vector for `l`. A highest vector generates an irreducible
subrepresentation.

*Sources.* For the tensor powers of `V` this is due to A. Sergeev, Mat. Sb. 123 (1984) 422, and A. Berele and A. Regev,
Adv. Math. 64 (1987) 118; see S.-J. Cheng and W. Wang, arXiv:1001.0074, Theorem 3.3.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open LinearOPE

universe u

namespace GlRep

/-! ### Sections of surjective homomorphisms -/

section Section

variable {K : Type*} [Field K] [CharZero K] {I : Type*} [DecidableEq I] {p : I → Parity} {J J' : Type*}
  {τ : GlRep K p J} {σ : GlRep K p J'}

/-- **Complete reducibility for quotients.** Let `f` be a surjective map that commutes with the matrix units, from a
representation with a finite basis and a positive rational form. Then `f` has a right inverse that commutes with the
matrix units. -/
private theorem HasRationalForm.exists_section [Finite J] (h : τ.HasRationalForm) {o : List I} (ho : IsOrder o)
    {f : (J →₀ K) →ₗ[K] (J' →₀ K)} (hf : ∀ x v, f (τ.op x v) = σ.op x (f v)) (hs : Function.Surjective f) :
    ∃ g : (J' →₀ K) →ₗ[K] (J →₀ K), (∀ x v, g (σ.op x v) = τ.op x (g v)) ∧ ∀ v, f (g v) = v := by
  have hk : τ.IsInvariant (LinearMap.ker f) := fun x v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hf, hv, map_zero]
  obtain ⟨C, hC, hkC⟩ := h.exists_isCompl ho hk
  -- the restriction of `f` to the complement of the kernel is bijective
  have hb : Function.Bijective (f.domRestrict C) := by
    constructor
    · rintro ⟨v, hv⟩ ⟨w, hw⟩ h0
      have h1 : f v = f w := h0
      have h2 := Submodule.disjoint_def.mp hkC.disjoint (v - w)
        (LinearMap.mem_ker.mpr (by rw [map_sub, h1, sub_self])) (C.sub_mem hv hw)
      exact Subtype.ext (sub_eq_zero.mp h2)
    · intro w
      obtain ⟨v, rfl⟩ := hs w
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hkC.sup_eq_top ▸ Submodule.mem_top : v ∈ LinearMap.ker f ⊔ C)
      refine ⟨⟨b, hb⟩, ?_⟩
      rw [map_add, LinearMap.mem_ker.mp ha, zero_add]
      rfl
  let e := LinearEquiv.ofBijective _ hb
  have he : ∀ v, f (e.symm v : J →₀ K) = v := fun v => e.apply_symm_apply v
  refine ⟨C.subtype ∘ₗ e.symm.toLinearMap, fun x v => ?_, he⟩
  have h1 : e.symm (σ.op x v) = ⟨τ.op x (e.symm v), hC x _ (e.symm v).2⟩ := e.injective (by
    rw [e.apply_symm_apply]
    change _ = f (τ.op x (e.symm v))
    rw [hf, he])
  exact congrArg Subtype.val h1

end Section

/-! ### The multiplication of the symmetric algebra -/

section Multiplication

variable (K : Type*) [Field K] [CharZero K] {I : Type u} [DecidableEq I] [Fintype I] (p : I → Parity) (k : ℕ)

/-- **The multiplication** `V ⊗ Sym^k(V) → Sym^{k+1}(V)`, `e_a ⊗ u ↦ e_a u`. -/
private def mulMap : (I × SymIndex p k →₀ K) →ₗ[K] (SymIndex p (k + 1) →₀ K) :=
  liftPair (Finsupp.linearCombination K fun a => setProj K _ ∘ₗ mulVar K p a ∘ₗ setIncl K _)

variable {K p k}

omit [CharZero K] in
/-- The multiplication with a variable maps the monomials of degree `k` to multiples of monomials of degree `k + 1`. -/
private theorem mulVar_support (a : I) (u : SymIndex p k →₀ K) (m : I → ℕ) (hm : ¬IsSymIndex p (k + 1) m) :
    mulVar K p a (setIncl K _ u) m = 0 := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, Finsupp.add_apply, hu, hv, add_zero]
  | single n c =>
    rw [setIncl_single, mulVar_single]
    by_contra h
    have h1 : m = n.1 + Pi.single a 1 := by
      by_contra h1
      exact h (Finsupp.single_eq_of_ne h1)
    rw [h1, Finsupp.single_eq_same] at h
    exact hm (h1 ▸ n.2.add (n.2.eq_zero_of_upCoeff_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul h))))

omit [CharZero K] in
/-- The value of the multiplication on `e_a ⊗ u`. -/
private theorem setIncl_mulMap (a : I) (c : K) (u : SymIndex p k →₀ K) :
    setIncl K _ (mulMap K p k (coordTensor (Finsupp.single a c) u)) = c • mulVar K p a (setIncl K _ u) := by
  rw [mulMap, liftPair_coordTensor, Finsupp.linearCombination_single, LinearMap.smul_apply, map_smul]
  exact congrArg _ (setIncl_setProj fun m hm => mulVar_support a u m hm)

/-- The multiplication commutes with the matrix units. -/
private theorem mulMap_op (x : I × I) (v : I × SymIndex p k →₀ K) :
    mulMap K p k (((vectorRep K p).tensor (sym K p k)).op x v) = (sym K p (k + 1)).op x (mulMap K p k v) := by
  refine LinearMap.congr_fun (Finsupp.lhom_ext (φ := mulMap K p k ∘ₗ ((vectorRep K p).tensor (sym K p k)).op x)
    (ψ := (sym K p (k + 1)).op x ∘ₗ mulMap K p k) fun ⟨a, m⟩ c => ?_) v
  have h1 : Finsupp.single (a, m) c = coordTensor (Finsupp.single a 1) (Finsupp.single m c) := by
    rw [coordTensor_single, one_mul]
  have hop : ∀ (k : ℕ) (x : I × I) (u : SymIndex p k →₀ K),
      setIncl K _ ((sym K p k).op x u) = symOp K p x (setIncl K _ u) := fun k x u => by
    rw [← symAlg_op]
    exact (isHom_setIncl _ _).map_op x u
  refine setIncl_injective ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, tensor_op, map_add, map_add, hop, setIncl_mulMap, one_smul]
  generalize Finsupp.single m c = u
  obtain ⟨b, d⟩ := x
  have h2 : (vectorRep K p).op (b, d) (Finsupp.single a 1) = if d = a then Finsupp.single b 1 else 0 := by
    rw [op_single, one_smul]
    rfl
  have h3 : (vectorRep K p).signOp (p b + p d) (Finsupp.single a (1 : K)) =
      Finsupp.single a (Parity.koszulSign K (p b + p d) (p a)) := by
    rw [signOp_single, mul_one]
    rfl
  dsimp only
  rw [h2, h3, setIncl_mulMap, hop, symOp, LinearMap.comp_apply, LinearMap.comp_apply, derVar_mulVar, map_add, map_smul,
    mulVar_mulVar K p b a, smul_smul, Parity.koszulSign_add_left, mul_comm (Parity.koszulSign K (p b) (p a)), add_comm]
  congr 1
  split_ifs
  · rw [setIncl_mulMap, one_smul]
  · rw [coordTensor_zero_left, map_zero, map_zero, map_zero]

omit [CharZero K] in
/-- The multiplication is surjective. -/
private theorem mulMap_surjective : Function.Surjective (mulMap K p k) := by
  intro w
  induction w using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add u v hu hv =>
    obtain ⟨u, rfl⟩ := hu
    obtain ⟨v, rfl⟩ := hv
    exact ⟨u + v, map_add _ _ _⟩
  | single m c =>
    -- a variable that occurs in the monomial
    obtain ⟨a, ha⟩ : ∃ a, m.1 a ≠ 0 := by
      by_contra h
      push Not at h
      have h1 := m.2.2
      rw [Finset.sum_eq_zero fun i _ => h i] at h1
      exact Nat.succ_ne_zero k h1.symm
    let d : K := moveSign K p a (m.1 - Pi.single a 1) * upCoeff K (p a) ((m.1 - Pi.single a 1 : I → ℕ) a)
    have hd : d ≠ 0 := by
      refine mul_ne_zero (left_ne_zero_of_mul_eq_one (moveSign_mul_self K p a _)) ?_
      rw [Pi.sub_apply, Pi.single_eq_same]
      cases h3 : p a
      · exact one_ne_zero
      · have h4 := m.2.1 a h3
        have h5 : m.1 a - 1 = 0 := by omega
        rw [h5]
        simp [upCoeff]
    refine ⟨coordTensor (Finsupp.single a 1) (Finsupp.single ⟨_, m.2.sub ha⟩ (c / d)), setIncl_injective ?_⟩
    rw [setIncl_mulMap, one_smul, setIncl_single, setIncl_single, mulVar_single, sub_add_single ha]
    refine congrArg (fun r : K => Finsupp.single m.1 r) ?_
    exact div_mul_cancel₀ c hd

end Multiplication

/-! ### Embeddings into tensor powers -/

section Embeddings

variable {K : Type*} [Field K] {I : Type u} [DecidableEq I] {p : I → Parity} {J J' L : Type*}

/-- A map that commutes with the matrix units on the second factor of a tensor product. No condition on the parity is
necessary. -/
private theorem mapPair_id_op {ρ : GlRep K p J} {σ : GlRep K p J'} {τ : GlRep K p L} {g : (J' →₀ K) →ₗ[K] (L →₀ K)}
    (hg : ∀ x v, g (σ.op x v) = τ.op x (g v)) (x : I × I) (v : J × J' →₀ K) :
    mapPair LinearMap.id g ((ρ.tensor σ).op x v) = (ρ.tensor τ).op x (mapPair LinearMap.id g v) := by
  refine LinearMap.congr_fun (linearMap_ext_coordTensor (f := mapPair LinearMap.id g ∘ₗ (ρ.tensor σ).op x)
    (g := (ρ.tensor τ).op x ∘ₗ mapPair LinearMap.id g) fun u v => ?_) v
  simp only [LinearMap.comp_apply, tensor_op, map_add, mapPair_coordTensor, LinearMap.id_apply, hg]

/-- The tensor power without factors: all matrix units act by zero. -/
private theorem tensorPower_zero_op (ρ : GlRep K p J) (x : I × I) (v : TensorIndex J 0 →₀ K) :
    (ρ.tensorPower 0).op x v = 0 := zeroAction_op K p _ x v

/-- **The tensor product of two tensor powers** is a tensor power. -/
theorem tensorPower_add (ρ : GlRep K p J) (r s : ℕ) :
    ((ρ.tensorPower r).tensor (ρ.tensorPower s)).Equivalent (ρ.tensorPower (r + s)) := by
  induction r with
  | zero =>
    rw [Nat.zero_add]
    exact zeroAction_tensor (U := PUnit) _
  | succ r ih =>
    rw [Nat.succ_add]
    exact (tensor_assoc ρ (ρ.tensorPower r) (ρ.tensorPower s)).trans ((Equivalent.refl ρ).tensor ih)

variable [CharZero K] [Fintype I]

/-- **The symmetric powers are subrepresentations of the tensor powers**, up to the parities of the basis vectors: there
is an injective linear map that commutes with the matrix units. -/
private theorem exists_sym_embedding (k : ℕ) :
    ∃ g : (SymIndex p k →₀ K) →ₗ[K] (TensorIndex I k →₀ K), Function.Injective g ∧
      ∀ x v, g ((sym K p k).op x v) = ((vectorRep K p).tensorPower k).op x (g v) := by
  induction k with
  | zero =>
    -- there is only one monomial of degree zero, and the matrix units annihilate it
    have h1 : ∀ m : SymIndex p 0, m.1 = fun _ => 0 := fun m => funext fun i =>
      Finset.sum_eq_zero_iff.mp m.2.2 i (Finset.mem_univ i)
    refine ⟨Finsupp.lmapDomain K K fun _ => .unit, Finsupp.mapDomain_injective fun m m' _ =>
      Subtype.ext ((h1 m).trans (h1 m').symm), fun x v => ?_⟩
    have h2 : (sym K p 0).op x v = 0 := linComb_eq_zero (fun m => Finsupp.ext fun m' => by
      by_contra h
      exact (of_sym_act_ne_zero h).2.1 (congrFun (h1 m) _)) v
    rw [h2, map_zero, tensorPower_zero_op]
  | succ k ih =>
    obtain ⟨g, hg, hg'⟩ := ih
    obtain ⟨s, hs, hs'⟩ := ((hasRationalForm_vectorRep (K := K) (p := p)).tensor (hasRationalForm_sym k)).exists_section
      (isOrder_evenOdd p) (f := mulMap K p k) mulMap_op mulMap_surjective
    let G : (SymIndex p (k + 1) →₀ K) →ₗ[K] (I × TensorIndex I k →₀ K) := mapPair LinearMap.id g ∘ₗ s
    have h1 : Function.Injective G := by
      rw [LinearMap.coe_comp]
      exact (mapPair_injective Function.injective_id hg).comp (Function.LeftInverse.injective hs')
    have h2 : ∀ x v, G ((sym K p (k + 1)).op x v) =
        ((vectorRep K p).tensor ((vectorRep K p).tensorPower k)).op x (G v) := fun x v => by
      rw [LinearMap.comp_apply, hs, mapPair_id_op hg', LinearMap.comp_apply]
    exact ⟨G, h1, h2⟩

omit [CharZero K] [Fintype I] in
/-- There is an injective linear map from the tensor power for the opposite parities of all indices to the tensor power
that commutes with the matrix units. -/
private theorem exists_parity_embedding {p' : I → Parity} (hp : ∀ i, p i = p' i + .odd) (k : ℕ) :
    ∃ g : (TensorIndex I k →₀ K) →ₗ[K] (TensorIndex I k →₀ K), Function.Injective g ∧
      ∀ x v, g (((vectorRep K p).tensorPower k).op x v) = ((vectorRep K p').tensorPower k).op x (g v) := by
  have hpp : ∀ a b, p a + p b = p' a + p' b := fun a b => by
    rw [hp, hp]
    cases p' a <;> cases p' b <;> rfl
  induction k with
  | zero =>
    exact ⟨LinearMap.id, Function.injective_id, fun x v => by
      rw [tensorPower_zero_op, tensorPower_zero_op, map_zero]⟩
  | succ k ih =>
    obtain ⟨g, hg, hg'⟩ := ih
    let σ := (vectorRep K p').tensorPower k
    refine ⟨mapPair LinearMap.id (σ.signOp .odd ∘ₗ g), mapPair_injective Function.injective_id (by
      rw [LinearMap.coe_comp]
      exact (Function.LeftInverse.injective (σ.signOp_self .odd)).comp hg), fun x => ?_⟩
    refine LinearMap.congr_fun (linearMap_ext_coordTensor
      (f := mapPair LinearMap.id (σ.signOp .odd ∘ₗ g) ∘ₗ ((vectorRep K p).tensor ((vectorRep K p).tensorPower k)).op x)
      (g := ((vectorRep K p').tensor σ).op x ∘ₗ mapPair LinearMap.id (σ.signOp .odd ∘ₗ g)) fun u v => ?_)
    have h1 : (vectorRep K p).op x u = (vectorRep K p').op x u := rfl
    have h2 : (vectorRep K p).signOp (p x.1 + p x.2) u = Parity.koszulSign K (p' x.1 + p' x.2) .odd •
        (vectorRep K p').signOp (p' x.1 + p' x.2) u := by
      ext a
      rw [Finsupp.smul_apply, signOp_apply, signOp_apply, smul_eq_mul, ← mul_assoc, hpp]
      change Parity.koszulSign K _ (p a) * _ = Parity.koszulSign K _ _ * Parity.koszulSign K _ (p' a) * _
      rw [hp, Parity.koszulSign_add_right, mul_comm (Parity.koszulSign K _ .odd)]
    simp only [LinearMap.comp_apply, tensor_op, map_add, mapPair_coordTensor, LinearMap.id_apply]
    rw [h1, h2, hg', op_signOp, coordTensor_smul_left, coordTensor_smul_right, Parity.koszulSign_comm K .odd]

variable {ρ : GlRep K p J} {l : YoungDiagram}

variable (K) in
/-- The tensor power `V^(⊗ |l|)` contains a highest vector whose weight is the reading of `l` along one order. -/
private theorem exists_isHighest_tensorPower (l : YoungDiagram) (hl : InHook p l) :
    ∃ o v, IsOrder o ∧ ((vectorRep K p).tensorPower l.card).IsHighest o (fun i => diagramReading p l o i) v := by
  induction hn : l.card using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  subst hn
  by_cases h0 : l = ⊥
  · subst h0
    let v : TensorIndex I 0 →₀ K := Finsupp.single .unit 1
    have h1 : ∀ i, ((vectorRep K p).tensorPower 0).op (i, i) v = ((diagramReading p ⊥ (evenOdd p) i : ℤ) : K) • v :=
      fun i => by rw [tensorPower_zero_op, diagramReading_bot, Nat.cast_zero, Int.cast_zero, zero_smul]
    exact ⟨evenOdd p, v, isOrder_evenOdd p, fun h => one_ne_zero (Finsupp.single_eq_zero.mp h), h1,
      List.pairwise_of_forall fun a b => tensorPower_zero_op _ _ _⟩
  · obtain ⟨l', A, B, q, hl', ho, hA, hq, hr, hc⟩ := exists_diagramStrip hl h0
    have h1 : 0 < A.length := List.length_pos_iff.mpr hA
    obtain ⟨o', v', ho', hv'⟩ := ih _ (by omega) l' hl' rfl
    -- the irreducible subrepresentation of type `l'` contains a highest vector for the new order
    obtain ⟨w, hw⟩ : ∃ w, ((vectorRep K p).tensorPower l'.card).IsHighest (A ++ B)
        (fun i => diagramReading p l' (A ++ B) i) w := by
      obtain ⟨n, X, f, hX, hf, hi⟩ := ((isPolynomial_vectorRep K p).tensorPower l'.card).exists_subrep_of_isHighest
        ho' hv' ((diagramRest_eq_bot_iff_inHook ho').mpr hl')
      obtain ⟨-, y, hy⟩ := hX.exists_isHighest ho
      exact ⟨f y, hy.map hf.map_op fun h => hy.ne_zero ((map_eq_zero_iff f hi).mp h)⟩
    -- the highest vector of the symmetric or exterior power
    obtain ⟨σ, z, -, -, -, hσ, hz⟩ := exists_isHighest_diagramStrip (K := K) ho hq
    obtain ⟨g, hg, hg'⟩ : ∃ g : (SymIndex (fun i => p i + q + .odd) A.length →₀ K) →ₗ[K] (TensorIndex I A.length →₀ K),
        Function.Injective g ∧ ∀ x v, g (σ.op x v) = ((vectorRep K p).tensorPower A.length).op x (g v) := by
      obtain ⟨g₁, h2, h3⟩ := exists_sym_embedding (K := K) (p := fun i => p i + q + .odd) A.length
      cases q
      · obtain ⟨g₂, h4, h5⟩ := exists_parity_embedding (K := K) (p := fun i => p i + .even + .odd) (p' := p)
          (fun i => by rw [Parity.add_even]) A.length
        exact ⟨g₂ ∘ₗ g₁, by rw [LinearMap.coe_comp]; exact h4.comp h2, fun x v => by
          rw [LinearMap.comp_apply, hσ, h3, h5]; rfl⟩
      · have h4 : (fun i => p i + .odd + .odd) = p := funext fun i => by cases p i <;> rfl
        refine ⟨g₁, h2, fun x v => ?_⟩
        rw [hσ, h3]
        exact congrArg (fun p' : I → Parity => ((vectorRep K p').tensorPower A.length).op x (g₁ v)) h4
    have h2 := GlRep.IsHighest.coordTensor hw (hz.map hg' fun h => hz.ne_zero ((map_eq_zero_iff g hg).mp h))
    obtain ⟨e, he⟩ := tensorPower_add (vectorRep K p) l'.card A.length
    have h3 := h2.map (f := e.toLinearMap) he.map_op fun h => h2.ne_zero (e.map_eq_zero_iff.mp h)
    have h4 : (fun i => (diagramReading p l (A ++ B) i : ℤ)) =
        fun i => (diagramReading p l' (A ++ B) i : ℤ) + ((if i ∈ A then 1 else 0 : ℕ) : ℤ) := funext fun i => by
      rw [hr i, Nat.cast_add]
    rw [hc]
    exact ⟨A ++ B, e (coordTensor w (g z)), ho, h4 ▸ h3⟩

variable (K) in
/-- **Existence in the tensor powers of the defining representation.** For every Young diagram `l` in the hook the
tensor power `V^(⊗ |l|)`, where `|l|` is the number of the cells of `l`, has a subrepresentation of covariant type
`l`. -/
theorem exists_isCovariant_tensorPower (hl : InHook p l) :
    ∃ (n : ℕ) (X : GlRep K p (Fin n)) (f : (Fin n →₀ K) →ₗ[K] (TensorIndex I l.card →₀ K)),
      X.IsCovariant l ∧ X.IsHom ((vectorRep K p).tensorPower l.card) f ∧ Function.Injective f := by
  obtain ⟨o, v, ho, hv⟩ := exists_isHighest_tensorPower K l hl
  -- the subrepresentation that is generated by the highest vector
  exact ((isPolynomial_vectorRep K p).tensorPower l.card).exists_subrep_of_isHighest ho hv
    ((diagramRest_eq_bot_iff_inHook ho).mpr hl)

/-- **The representations of covariant type occur in the tensor powers of the defining representation.** A
representation of covariant type `l` is a subrepresentation of `V^(⊗ |l|)`, up to a shift of the parities, where `|l|`
is the number of the cells of `l`. -/
theorem IsCovariant.exists_hom_tensorPower (h : ρ.IsCovariant l) :
    ∃ (q : Parity) (f : (J →₀ K) →ₗ[K] (TensorIndex I l.card →₀ K)),
      ρ.IsHom (((vectorRep K p).tensorPower l.card).shift q) f ∧ Function.Injective f := by
  obtain ⟨n, X, f, hX, hf, hi⟩ := exists_isCovariant_tensorPower K h.inHook
  obtain ⟨q, g, hg⟩ := h.exists_equivalent hX
  exact ⟨q, f ∘ₗ g.toLinearMap, (hf.shift q).comp hg, by rw [LinearMap.coe_comp]; exact hi.comp g.injective⟩

variable (K) in
/-- **Existence in the tensor powers of the dual of the defining representation.** For every Young diagram `l` in the
hook the tensor power `(V^*)^(⊗ |l|)`, where `|l|` is the number of the cells of `l`, has a subrepresentation of
contravariant type `l`. -/
theorem exists_isContravariant_tensorPower (hl : InHook p l) :
    ∃ (n : ℕ) (X : GlRep K p (Fin n)) (f : (Fin n →₀ K) →ₗ[K] (TensorIndex I l.card →₀ K)),
      X.IsContravariant l ∧ X.IsHom ((vectorRep K p).dual.tensorPower l.card) f ∧ Function.Injective f := by
  obtain ⟨n, X, f, hX, hf, hi⟩ := exists_isCovariant_tensorPower K hl
  obtain ⟨g, hg⟩ := twist_tensorPower (vectorRep K p) l.card
  rw [dual_vectorRep]
  exact ⟨n, X.twist, g.toLinearMap ∘ₗ f, isCovariant_iff.mp hX, hg.comp hf.twist, by
    rw [LinearMap.coe_comp]; exact g.injective.comp hi⟩

/-- **The representations of contravariant type occur in the tensor powers of the dual of the defining
representation.** A representation of contravariant type `l` is a subrepresentation of `(V^*)^(⊗ |l|)`, up to a shift
of the parities, where `|l|` is the number of the cells of `l`. -/
theorem IsContravariant.exists_hom_tensorPower (h : ρ.IsContravariant l) :
    ∃ (q : Parity) (f : (J →₀ K) →ₗ[K] (TensorIndex I l.card →₀ K)),
      ρ.IsHom (((vectorRep K p).dual.tensorPower l.card).shift q) f ∧ Function.Injective f := by
  obtain ⟨n, X, f, hX, hf, hi⟩ := exists_isContravariant_tensorPower K h.inHook
  obtain ⟨q, g, hg⟩ := h.exists_equivalent hX
  exact ⟨q, f ∘ₗ g.toLinearMap, (hf.shift q).comp hg, by rw [LinearMap.coe_comp]; exact hi.comp g.injective⟩

end Embeddings

end GlRep

end VertexAlgebraTools
