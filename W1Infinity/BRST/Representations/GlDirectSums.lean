module

public import W1Infinity.BRST.Representations.GlMorphisms

/-!
# Direct sums of representations, and representations on a part of the basis

* `GlRep.sigma X`: the direct sum of a family of representations `X k`, with the inclusions `sigmaIncl` and the
  projections `sigmaProj`. The basis of the direct sum consists of the pairs `(k, j)`, where `j` belongs to the basis of
  `X k`. A linear map on the direct sum is determined by its values on the summands (`linearMap_ext_sigma`), and
  `sigmaLift` is the linear map that is given by linear maps on the summands.
* `sigma_congr`, `sigma_equivalent`: direct sums of equivalent representations are equivalent, and the order of the
  summands does not matter.
* `GlRep.ofSet`: the subrepresentation that is spanned by a set of basis vectors, with the inclusion `setIncl` and the
  projection `setProj` of the free modules.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA LinearOPE

namespace GlRep

variable {K : Type*} [CommRing K] {I : Type*} [DecidableEq I] {p : I → Parity} {J : Type*}

/-! ### Direct sums -/

section Sigma

variable {κ : Type*} {J : κ → Type*} (X : ∀ k, GlRep K p (J k))

/-- The inclusion of the summand with the index `k` in a direct sum of modules with bases. -/
def sigmaIncl (K : Type*) [CommRing K] (J : κ → Type*) (k : κ) : (J k →₀ K) →ₗ[K] ((Σ k, J k) →₀ K) :=
  Finsupp.lmapDomain K K (Sigma.mk k)

/-- The inclusion maps the basis vector `j` of the summand `k` to the basis vector `(k, j)`. -/
theorem sigmaIncl_single (k : κ) (j : J k) (c : K) :
    sigmaIncl K J k (Finsupp.single j c) = Finsupp.single ⟨k, j⟩ c := Finsupp.mapDomain_single

/-- The inclusions are injective. -/
theorem sigmaIncl_injective (k : κ) : Function.Injective (sigmaIncl K J k) :=
  Finsupp.mapDomain_injective sigma_mk_injective

/-- The coordinates of the inclusion for the same summand. -/
theorem sigmaIncl_apply (k : κ) (u : J k →₀ K) (j : J k) : sigmaIncl K J k u ⟨k, j⟩ = u j :=
  Finsupp.mapDomain_apply_of_injective sigma_mk_injective u j

/-- The coordinates of the inclusion for the other summands are zero. -/
theorem sigmaIncl_apply_of_ne {k k' : κ} (h : k ≠ k') (u : J k →₀ K) (j : J k') : sigmaIncl K J k u ⟨k', j⟩ = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨i, hi⟩; exact h (congrArg Sigma.fst hi))

/-- **The direct sum** of a family of representations. Its basis consists of the pairs `(k, j)`, where `j` is a basis
vector of the representation `X k`. -/
def sigma : GlRep K p (Σ k, J k) where
  par j := (X j.1).par j.2
  act x j := sigmaIncl K J j.1 ((X j.1).act x j.2)
  act_par x j i hi := by
    classical
    obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hi)
    exact (X j.1).act_par x j.2 i' hi'
  act_lin x y j := by
    obtain ⟨k, j⟩ := j
    have h1 : ∀ x u, Finsupp.linearCombination K (fun j : Σ k, J k => sigmaIncl K J j.1 ((X j.1).act x j.2))
        (sigmaIncl K J k u) = sigmaIncl K J k ((X k).op x u) := fun x u => by
      induction u using Finsupp.induction_linear with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | single i c => rw [sigmaIncl_single, Finsupp.linearCombination_single, op_single, map_smul]
    rw [h1, h1, ← map_linComb, (X k).act_lin, map_sub, map_smul]
    rfl
  wt j := (X j.1).wt j.2
  act_diag i j := by rw [(X j.1).act_diag, sigmaIncl_single]

/-- The inclusions of the summands are homomorphisms. -/
theorem isHom_sigmaIncl (k : κ) : (X k).IsHom (sigma X) (sigmaIncl K J k) := by
  constructor
  · intro x u
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | single i c => rw [sigmaIncl_single, op_single, op_single, map_smul]; rfl
  · intro u
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | single i c => rw [sigmaIncl_single, signOp_single, signOp_single, sigmaIncl_single]; rfl

/-- The projection of a direct sum to the summand with the index `k`. -/
def sigmaProj (K : Type*) [CommRing K] (J : κ → Type*) (k : κ) : ((Σ k, J k) →₀ K) →ₗ[K] (J k →₀ K) :=
  Finsupp.lcomapDomain (Sigma.mk k) sigma_mk_injective

/-- The coordinates of the projection. -/
theorem sigmaProj_apply (k : κ) (u : (Σ k, J k) →₀ K) (j : J k) : sigmaProj K J k u j = u ⟨k, j⟩ := rfl

/-- The projection to the same summand is a left inverse of the inclusion. -/
theorem sigmaProj_sigmaIncl (k : κ) (u : J k →₀ K) : sigmaProj K J k (sigmaIncl K J k u) = u := by
  ext j
  rw [sigmaProj_apply, sigmaIncl_apply]

/-- The projection to a different summand annihilates the image of the inclusion. -/
theorem sigmaProj_sigmaIncl_of_ne {k k' : κ} (h : k' ≠ k) (u : J k' →₀ K) :
    sigmaProj K J k (sigmaIncl K J k' u) = 0 := by
  ext j
  rw [sigmaProj_apply, sigmaIncl_apply_of_ne h]
  rfl

/-- Two linear maps on a direct sum are equal if they are equal on all summands. -/
theorem linearMap_ext_sigma {M : Type*} [AddCommGroup M] [Module K M] {f g : ((Σ k, J k) →₀ K) →ₗ[K] M}
    (h : ∀ k u, f (sigmaIncl K J k u) = g (sigmaIncl K J k u)) : f = g := by
  refine Finsupp.lhom_ext fun ⟨k, j⟩ c => ?_
  have h1 := h k (Finsupp.single j c)
  rwa [sigmaIncl_single] at h1

/-- The projections to the summands are homomorphisms. -/
theorem isHom_sigmaProj (k : κ) : (sigma X).IsHom (X k) (sigmaProj K J k) := by
  constructor
  · intro x
    refine LinearMap.congr_fun (linearMap_ext_sigma (f := sigmaProj K J k ∘ₗ (sigma X).op x)
      (g := (X k).op x ∘ₗ sigmaProj K J k) fun k' u => ?_)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← (isHom_sigmaIncl X k').map_op]
    by_cases h : k' = k
    · subst h
      rw [sigmaProj_sigmaIncl, sigmaProj_sigmaIncl]
    · rw [sigmaProj_sigmaIncl_of_ne h, sigmaProj_sigmaIncl_of_ne h, map_zero]
  · refine LinearMap.congr_fun (linearMap_ext_sigma (f := sigmaProj K J k ∘ₗ (sigma X).signOp .odd)
      (g := (X k).signOp .odd ∘ₗ sigmaProj K J k) fun k' u => ?_)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← (isHom_sigmaIncl X k').map_sign]
    by_cases h : k' = k
    · subst h
      rw [sigmaProj_sigmaIncl, sigmaProj_sigmaIncl]
    · rw [sigmaProj_sigmaIncl_of_ne h, sigmaProj_sigmaIncl_of_ne h, map_zero]

/-- A vector of a direct sum of finitely many summands is the sum of its components. -/
theorem sum_sigmaProj [Fintype κ] (u : (Σ k, J k) →₀ K) : ∑ k, sigmaIncl K J k (sigmaProj K J k u) = u := by
  classical
  ext ⟨k, j⟩
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k (fun k' _ h => sigmaIncl_apply_of_ne h _ _) (by simp),
    sigmaIncl_apply, sigmaProj_apply]

/-- The linear map on a direct sum that is given by linear maps on the summands. -/
def sigmaLift {M : Type*} [AddCommGroup M] [Module K M] (f : ∀ k, (J k →₀ K) →ₗ[K] M) :
    ((Σ k, J k) →₀ K) →ₗ[K] M := Finsupp.linearCombination K fun s => f s.1 (Finsupp.single s.2 1)

/-- The value of the map that is given by linear maps on the summands, on the vectors of a summand. -/
theorem sigmaLift_sigmaIncl {M : Type*} [AddCommGroup M] [Module K M] (f : ∀ k, (J k →₀ K) →ₗ[K] M) (k : κ)
    (u : J k →₀ K) : sigmaLift f (sigmaIncl K J k u) = f k u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single j c =>
    rw [sigmaIncl_single, sigmaLift, Finsupp.linearCombination_single, ← map_smul, Finsupp.smul_single, smul_eq_mul,
      mul_one]

/-- The linear map on a direct sum that is given by homomorphisms on the summands is a homomorphism. -/
theorem isHom_sigmaLift {J' : Type*} {σ : GlRep K p J'} {f : ∀ k, (J k →₀ K) →ₗ[K] (J' →₀ K)}
    (hf : ∀ k, (X k).IsHom σ (f k)) : (sigma X).IsHom σ (sigmaLift f) := by
  constructor
  · intro x
    refine LinearMap.congr_fun (linearMap_ext_sigma (f := sigmaLift f ∘ₗ (sigma X).op x)
      (g := σ.op x ∘ₗ sigmaLift f) fun k u => ?_)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← (isHom_sigmaIncl X k).map_op, sigmaLift_sigmaIncl,
      sigmaLift_sigmaIncl, (hf k).map_op]
  · refine LinearMap.congr_fun (linearMap_ext_sigma (f := sigmaLift f ∘ₗ (sigma X).signOp .odd)
      (g := σ.signOp .odd ∘ₗ sigmaLift f) fun k u => ?_)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← (isHom_sigmaIncl X k).map_sign, sigmaLift_sigmaIncl,
      sigmaLift_sigmaIncl, (hf k).map_sign]

/-- A homomorphism that maps the basis vectors bijectively to basis vectors is an equivalence. -/
theorem equivalent_of_basis {J J' : Type*} {ρ : GlRep K p J} {σ : GlRep K p J'} (g : J ≃ J')
    {f : (J →₀ K) →ₗ[K] (J' →₀ K)} (hf : ρ.IsHom σ f) (h : ∀ j c, f (Finsupp.single j c) = Finsupp.single (g j) c) :
    ρ.Equivalent σ := by
  have h1 : ((Finsupp.domLCongr g : (J →₀ K) ≃ₗ[K] (J' →₀ K)) : (J →₀ K) →ₗ[K] (J' →₀ K)) = f :=
    Finsupp.lhom_ext fun j c => by rw [LinearEquiv.coe_coe, Finsupp.domLCongr_single, h]
  exact ⟨Finsupp.domLCongr g, h1 ▸ hf⟩

/-- **The order of the summands does not matter**: a bijection `e` of the index sets gives an equivalence of the direct
sum of the representations `X k` and the direct sum of the representations `X (e k)`. -/
theorem sigma_equivalent {κ' : Type*} (e : κ' ≃ κ) : (sigma X).Equivalent (sigma fun k => X (e k)) :=
  (equivalent_of_basis e.sigmaCongrLeft (isHom_sigmaLift _ fun k => isHom_sigmaIncl X (e k)) fun ⟨k, j⟩ c => by
    rw [← sigmaIncl_single (J := fun k => J (e k)), sigmaLift_sigmaIncl, sigmaIncl_single]
    rfl).symm

/-- The maps of direct sums that are given by isomorphisms of the summands and by their inverse maps are inverse to each
other. -/
private theorem sigmaLift_comp {L : κ → Type*} (f : ∀ k, (J k →₀ K) ≃ₗ[K] (L k →₀ K)) :
    sigmaLift (fun k => sigmaIncl K J k ∘ₗ (f k).symm.toLinearMap) ∘ₗ
      sigmaLift (fun k => sigmaIncl K L k ∘ₗ (f k).toLinearMap) = LinearMap.id := linearMap_ext_sigma fun k u => by
  rw [LinearMap.comp_apply, sigmaLift_sigmaIncl, LinearMap.comp_apply, sigmaLift_sigmaIncl, LinearMap.comp_apply]
  exact congrArg _ ((f k).symm_apply_apply u)

/-- **Direct sums of equivalent representations are equivalent.** -/
theorem sigma_congr {L : κ → Type*} {X : ∀ k, GlRep K p (J k)} {Y : ∀ k, GlRep K p (L k)}
    (h : ∀ k, (X k).Equivalent (Y k)) : (sigma X).Equivalent (sigma Y) := by
  choose f hf using h
  refine ⟨LinearEquiv.ofLinearMap (sigmaLift fun k => sigmaIncl K L k ∘ₗ (f k).toLinearMap)
    (sigmaLift fun k => sigmaIncl K J k ∘ₗ (f k).symm.toLinearMap) ?_ (sigmaLift_comp f), isHom_sigmaLift X fun k =>
      (isHom_sigmaIncl Y k).comp (hf k)⟩
  have h1 := sigmaLift_comp fun k => (f k).symm
  simp only [LinearEquiv.symm_symm] at h1
  exact h1

/-- Let `Φ` be a linear isomorphism of a module `V` with a direct sum. If an operator on `V` multiplies the summand with
the index `k` by the number `c k`, then it multiplies the coordinates for this summand by `c k`. -/
theorem apply_of_forall_sigmaIncl {V : Type*} [AddCommGroup V] [Module K V] (Φ : V ≃ₗ[K] ((Σ k, J k) →₀ K))
    (A : Module.End K V) (c : κ → K)
    (h : ∀ k u, A (Φ.symm (sigmaIncl K J k u)) = c k • Φ.symm (sigmaIncl K J k u)) (v : V) (s : Σ k, J k) :
    Φ (A v) s = c s.1 * Φ v s := by
  obtain ⟨u, rfl⟩ := Φ.symm.surjective v
  rw [Φ.apply_symm_apply]
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, map_add, Finsupp.add_apply, hu, hv, Finsupp.add_apply, mul_add]
  | single i a =>
    obtain ⟨k, j⟩ := i
    have h1 := h k (Finsupp.single j a)
    rw [sigmaIncl_single] at h1
    rw [h1, map_smul, Φ.apply_symm_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases h2 : s = ⟨k, j⟩
    · rw [h2]
    · rw [Finsupp.single_eq_of_ne h2, mul_zero, mul_zero]

end Sigma

/-! ### Subsets of the basis -/

section Subset

variable (ρ : GlRep K p J) {P : J → Prop}

/-- The inclusion of the space that is spanned by a part of a basis, given by the condition `P`. -/
def setIncl (K : Type*) [CommRing K] (P : J → Prop) : ({j // P j} →₀ K) →ₗ[K] (J →₀ K) :=
  Finsupp.lmapDomain K K Subtype.val

/-- The projection to the space that is spanned by a part of a basis, given by the condition `P`. It annihilates the
other basis vectors. -/
def setProj (K : Type*) [CommRing K] (P : J → Prop) : (J →₀ K) →ₗ[K] ({j // P j} →₀ K) :=
  Finsupp.lsubtypeDomain {j | P j}

/-- The inclusion maps the basis vectors of the part to the same vectors of the whole basis. -/
theorem setIncl_single (j : {j // P j}) (c : K) : setIncl K P (Finsupp.single j c) = Finsupp.single j.1 c :=
  Finsupp.mapDomain_single

/-- The coordinates of the inclusion for the basis vectors of the part. -/
theorem setIncl_apply (u : {j // P j} →₀ K) (j : {j // P j}) : setIncl K P u j = u j :=
  Finsupp.mapDomain_apply_of_injective Subtype.val_injective u j

/-- The coordinates of the inclusion for the other basis vectors are zero. -/
theorem setIncl_apply_of_not (u : {j // P j} →₀ K) {j : J} (h : ¬P j) : setIncl K P u j = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨i, rfl⟩; exact h i.2)

/-- The inclusion is injective. -/
theorem setIncl_injective : Function.Injective (setIncl (J := J) K P) :=
  Finsupp.mapDomain_injective Subtype.val_injective

/-- The coordinates of the projection. -/
theorem setProj_apply (u : J →₀ K) (j : {j // P j}) : setProj K P u j = u j := rfl

/-- The projection is a left inverse of the inclusion. -/
theorem setProj_setIncl (u : {j // P j} →₀ K) : setProj K P (setIncl K P u) = u := by
  ext j
  rw [setProj_apply, setIncl_apply]

/-- A vector is the inclusion of its projection, if its coordinates for the basis vectors outside of the part are zero.
-/
theorem setIncl_setProj {u : J →₀ K} (h : ∀ j, ¬P j → u j = 0) : setIncl K P (setProj K P u) = u := by
  ext j
  by_cases hj : P j
  · exact setIncl_apply (setProj K P u) ⟨j, hj⟩
  · rw [setIncl_apply_of_not _ hj, h j hj]

/-- **The subrepresentation that is spanned by a set of basis vectors**, given by the condition `P`. The assumption is
that the matrix units map the basis vectors of the set to combinations of basis vectors of the set. -/
def ofSet (hP : ∀ x j i, P j → ρ.act x j i ≠ 0 → P i) : GlRep K p {j // P j} where
  par j := ρ.par j
  act x j := setProj K P (ρ.act x j)
  act_par x j i hi := by
    refine ρ.act_par x j i (Finsupp.mem_support_iff.mpr ?_)
    rw [← setProj_apply]
    exact Finsupp.mem_support_iff.mp hi
  act_lin x y j := by
    have h1 : ∀ x u, setIncl K P (Finsupp.linearCombination K (fun j : {j // P j} => setProj K P (ρ.act x j)) u) =
        ρ.op x (setIncl K P u) := fun x u => by
      induction u using Finsupp.induction_linear with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | single i c =>
        rw [setIncl_single, Finsupp.linearCombination_single, op_single, map_smul,
          setIncl_setProj fun k hk => by_contra fun h => hk (hP x i k i.2 h)]
    refine setIncl_injective ?_
    rw [map_sub, map_smul, h1, h1, map_linComb, setIncl_setProj fun k hk => by_contra fun h => hk (hP y j k j.2 h),
      setIncl_setProj fun k hk => by_contra fun h => hk (hP x j k j.2 h)]
    refine Eq.trans ?_ (ρ.act_lin x y j)
    congr 2
    funext c
    exact setIncl_setProj fun k hk => by_contra fun h => hk (hP c j k j.2 h)
  wt j := ρ.wt j
  act_diag i j := setIncl_injective (by
    rw [setIncl_setProj fun k hk => by_contra fun h => hk (hP _ j k j.2 h), setIncl_single, ρ.act_diag])

/-- The inclusion of the subrepresentation is a homomorphism. -/
theorem isHom_setIncl (hP : ∀ x j i, P j → ρ.act x j i ≠ 0 → P i) : (ρ.ofSet hP).IsHom ρ (setIncl K P) := by
  constructor
  · intro x u
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | single i c =>
      rw [setIncl_single, op_single, op_single, map_smul]
      exact congrArg _ (setIncl_setProj fun k hk => by_contra fun h => hk (hP x i k i.2 h))
  · intro u
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | single i c => rw [setIncl_single, signOp_single, signOp_single, setIncl_single]; rfl

end Subset

end GlRep

end W1Infinity.BRST
