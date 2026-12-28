module

public import W1Infinity.BRST.Representations.HighestVectors
public import W1Infinity.BRST.LineOperators.Spaces.LettersTensor

import W1Infinity.BRST.Cohomology.ModuleGenerators
import W1Infinity.BRST.Cohomology.SuperLie
import Mathlib.Tactic.Abel

/-!
# The universal property of the modules with letters

Let `D` be a list of operator products, for example the one of the currents of `𝔤𝔩(I)`, and let `ρ` be a representation
of the Lie superalgebra of its simple poles with the basis vectors `m_j`. The algebra `Voa (D.extend ρ)` with the
letters `m_j` contains the module that is induced from `ρ`. This file proves its universal property.

* `exists_letterLift`: **the universal property.** Let `g` be a homomorphism from `Voa D` to a vertex superalgebra `B`,
  and let `F` be a linear map from the space of `ρ` to `B`. Suppose that the zero modes of the fields `g(a)` act on the
  vectors `F(u)` by `ρ`, and that the positive modes annihilate them. Then there is a linear map
  `L : Voa (D.extend ρ) → B` that extends `F` and commutes with the modes of all elements of `Voa D`.
* `exists_letterLift_tensor`: the same statement for a tensor product `Voa D₁ ⊗ Voa D₂` and a representation for `D₁`.
  The nonnegative modes of the fields of `D₂` have to annihilate the vectors `F(u)`.
* `LinearOPE.HasOPE.extend`: the case of a homomorphism. Let `φ_a` be vectors with the operator products `D`, and let
  `m'_j` be vectors on which their zero modes act by `ρ` and which their positive modes annihilate. If moreover `m'_j`
  has the parity of `m_j`, and if the vectors `m'_j` have regular operator products with each other, then the family
  `φ_a`, `m'_j` has the operator products `D.extend ρ`. So there is a homomorphism of vertex superalgebras with these
  values.
* `LinearOPE.HasOPE.satisfies_zeroMode`: the zero modes of currents of `𝔤𝔩(I)` satisfy the relations of the matrix
  units.
* `intertwine`, `intertwine_tensor`: a linear map that commutes with the modes of the generators commutes with the modes
  of all elements.

The map `L` in the first statement is not a homomorphism of vertex superalgebras in general. In exchange nothing is
assumed about the parity of the vectors `F(m_j)` and about their operator products with each other.

*Proof.* The operators `a₍ₘ₎(u, v) = (g(a)₍ₘ₎u, g(a)₍ₘ₎v)` and `m_j₍ₘ₎(u, v) = (0, F(m_j)₍ₘ₎u)` on `B × B` satisfy the
commutation relations of the modes of `D.extend ρ`, if `F(m_j)` has the parity of `m_j`. If it has the opposite parity,
one has to replace `u` by `(-1)^{|u|}u` in the second formula. In general `F(m_j)` is the sum of a vector of each kind,
and one takes the sum of the two operators. So there is a linear map from `Voa (D.extend ρ)` to `B × B` that maps the
vacuum to `(|0⟩, 0)` and commutes with the modes. Its second component is the map `L`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

/-! ### Maps that commute with the modes of the generators -/

section Intertwine

variable {K G A B : Type*} [CommRing K] [Algebra ℚ K] {D : LinearOPE K G} [AddCommGroup A] [Module K A]
  [VertexSuperAlgebra K A] [AddCommGroup B] [Module K B] [VertexSuperAlgebra K B] {L : A →ₗ[K] B}

/-- **A linear map that commutes with the modes of the generators commutes with the modes of all elements.** Here
`Voa D` acts on `A` and `B` through the homomorphisms `g` and `g'`. -/
theorem intertwine (g : VertexAlgHom K D.Voa A) (g' : VertexAlgHom K D.Voa B) (hL : ∀ a (n : ℤ) v,
    L (prod (𝕜 := K) n (g (Voa.gen D a)) v) = prod (𝕜 := K) n (g' (Voa.gen D a)) (L v)) (u : D.Voa) (n : ℤ) (v : A) :
    L (prod (𝕜 := K) n (g u) v) = prod (𝕜 := K) n (g' u) (L v) :=
  Cohomology.VertexSuperModule.map_act_of_gen (S := .ofHom g) (S' := .ofHom g') (N := ⊤) (fun _ _ _ _ => trivial)
    (fun a n v _ => hL a n v) u n trivial

variable {G₁ G₂ : Type*} {D₁ : LinearOPE K G₁} {D₂ : LinearOPE K G₂}

/-- A linear map that commutes with the modes of the generators of the two factors of a tensor product commutes with the
modes of all elements. -/
theorem intertwine_tensor (g : VertexAlgHom K (D₁.Voa ⊗[K] D₂.Voa) A) (g' : VertexAlgHom K (D₁.Voa ⊗[K] D₂.Voa) B)
    (h₁ : ∀ a (n : ℤ) v, L (prod (𝕜 := K) n (g (Voa.gen D₁ a ⊗ₜ vac (𝕜 := K))) v) =
      prod (𝕜 := K) n (g' (Voa.gen D₁ a ⊗ₜ vac (𝕜 := K))) (L v))
    (h₂ : ∀ a (n : ℤ) v, L (prod (𝕜 := K) n (g (vac (𝕜 := K) ⊗ₜ Voa.gen D₂ a)) v) =
      prod (𝕜 := K) n (g' (vac (𝕜 := K) ⊗ₜ Voa.gen D₂ a)) (L v)) (u : D₁.Voa ⊗[K] D₂.Voa) (n : ℤ) (v : A) :
    L (prod (𝕜 := K) n (g u) v) = prod (𝕜 := K) n (g' u) (L v) := by
  obtain ⟨u, rfl⟩ := (tensorEquiv D₁ D₂).surjective u
  refine intertwine (g.comp (toTensor D₁ D₂)) (g'.comp (toTensor D₁ D₂)) (fun a n v => ?_) u n v
  rcases a with a | a
  · change L (prod (𝕜 := K) n (g (toTensor D₁ D₂ _)) v) = prod (𝕜 := K) n (g' (toTensor D₁ D₂ _)) (L v)
    rw [toTensor_inl, h₁]
  · change L (prod (𝕜 := K) n (g (toTensor D₁ D₂ _)) v) = prod (𝕜 := K) n (g' (toTensor D₁ D₂ _)) (L v)
    rw [toTensor_inr, h₂]

end Intertwine

/-! ### The operators of the letters -/

section Letter

variable {K G J B : Type*} [CommRing K] [Algebra ℚ K] {D : LinearOPE K G} [AddCommGroup B] [Module K B]
  [VertexSuperAlgebra K B] {φ : G → B} {ρ : LetterRep D J} {F : J → B}

variable (K B) in
/-- The operator that is `1` on even vectors and `(-1)^r` on odd vectors. -/
private def signMap (r : Parity) : Module.End K B := proj (𝕜 := K) .even + sgn K r • proj (𝕜 := K) .odd

private theorem signMap_of_homog {q : Parity} {b : B} (hb : proj (𝕜 := K) q b = b) (r : Parity) :
    signMap K B r b = Parity.koszulSign K q r • b := by
  cases q
  · rw [signMap, LinearMap.add_apply, LinearMap.smul_apply, hb, proj_eq_zero_of_homog (by decide) hb, smul_zero,
      add_zero, Parity.koszulSign_even_left, one_smul]
  · rw [signMap, LinearMap.add_apply, LinearMap.smul_apply, hb, proj_eq_zero_of_homog (by decide) hb, zero_add, sgn]

private theorem signMap_prod {q : Parity} {a : B} (ha : proj (𝕜 := K) q a = a) (r : Parity) (n : ℤ) (b : B) :
    signMap K B r (prod (𝕜 := K) n a b) = Parity.koszulSign K q r • prod (𝕜 := K) n a (signMap K B r b) := by
  have key : ∀ s, signMap K B r (prod (𝕜 := K) n a (proj (𝕜 := K) s b)) =
      Parity.koszulSign K q r • prod (𝕜 := K) n a (signMap K B r (proj (𝕜 := K) s b)) := fun s => by
    rw [signMap_of_homog (isHomog_prod n ha (proj_self (𝕜 := K) s b)), signMap_of_homog (proj_self (𝕜 := K) s b),
      map_smul, smul_smul, Parity.koszulSign_add_left]
  rw [← proj_add (𝕜 := K) b]
  simp only [map_add, key, smul_add]

variable (ρ F) in
/-- The part of the mode `F(m_j)₍ₘ₎` that belongs to the part of `F` of the parity `r`. -/
private def letterMode (r : Parity) (j : J) (m : ℤ) : Module.End K B :=
  prod (𝕜 := K) m (proj (𝕜 := K) (ρ.par j + r) (F j)) ∘ₗ signMap K B r

variable (h : HasOPE D φ) (h0 : ∀ a j, prod (𝕜 := K) 0 (φ a) (F j) = Finsupp.linearCombination K F (ρ.act a j))
  (h1 : ∀ a j (n : ℕ), prod (𝕜 := K) ((n : ℤ) + 1) (φ a) (F j) = 0)
include h h0 h1

private theorem comm_letterMode (r : Parity) (a : G) (j : J) (m n : ℤ) (w : B) :
    prod (𝕜 := K) m (φ a) (letterMode ρ F r j n w) =
      Parity.koszulSign K (D.par a) (ρ.par j) • letterMode ρ F r j n (prod (𝕜 := K) m (φ a) w) +
        Finsupp.linearCombination K (fun i => letterMode ρ F r i (m + n) w) (ρ.act a j) := by
  -- the products of `φ a` with a homogeneous part of `F j`
  have h2 : ∀ (k : ℤ) (s : Parity), prod (𝕜 := K) k (φ a) (proj (𝕜 := K) s (F j)) =
      proj (𝕜 := K) (D.par a + s) (prod (𝕜 := K) k (φ a) (F j)) := fun k s => by
    have h3 : ∀ s', proj (𝕜 := K) (D.par a + s) (prod (𝕜 := K) k (φ a) (proj (𝕜 := K) s' (F j))) =
        if s' = s then prod (𝕜 := K) k (φ a) (proj (𝕜 := K) s (F j)) else 0 := fun s' => by
      have h4 := isHomog_prod (𝕜 := K) k (h.homog a) (proj_self (𝕜 := K) s' (F j))
      split_ifs with hs
      · rw [← hs, h4]
      · exact proj_eq_zero_of_homog (fun e => hs (by
          revert e
          cases D.par a <;> cases s <;> cases s' <;> decide)) h4
    conv_rhs => rw [← proj_add (𝕜 := K) (F j)]
    rw [map_add, map_add, h3, h3]
    cases s <;> simp
  have h3 : prod (𝕜 := K) 0 (φ a) (proj (𝕜 := K) (ρ.par j + r) (F j)) =
      Finsupp.linearCombination K (fun i => proj (𝕜 := K) (ρ.par i + r) (F i)) (ρ.act a j) := by
    rw [h2, h0, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum]
    refine Finsupp.sum_congr fun i hi => ?_
    rw [map_smul, ρ.act_par a j i hi, Parity.add_assoc]
  rw [letterMode, LinearMap.comp_apply, LinearMap.comp_apply, signMap_prod (h.homog a),
    Cohomology.comm_one (h.homog a) (proj_self (𝕜 := K) _ (F j)) fun k hk => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [h2, Nat.cast_add, Nat.cast_one, h1, map_zero], h3, map_smul, smul_smul, Parity.koszulSign_add_right]
  congr 1
  exact map_linComb ((prod (𝕜 := K) (V := B) (m + n)).flip (signMap K B r w)) _ _

variable (K φ ρ F) in
omit h h0 h1 in
/-- The operators of the generators of `D.extend ρ` on `B × B`. -/
private def pairOp : G ⊕ J → ℤ → Module.End K (B × B) := Sum.elim
  (fun a m => (prod (𝕜 := K) m (φ a)).prodMap (prod (𝕜 := K) m (φ a)))
  fun j m => LinearMap.inr K B B ∘ₗ (letterMode ρ F .even j m + letterMode ρ F .odd j m) ∘ₗ LinearMap.fst K B B

omit h0 h1 in
/-- The commutator of two currents. -/
private theorem pairOp_inl_inl (a b : G) (m n : ℤ) (w : B × B) :
    pairOp K φ ρ F (.inl a) m (pairOp K φ ρ F (.inl b) n w) =
      Parity.koszulSign K (D.par a) (D.par b) • pairOp K φ ρ F (.inl b) n (pairOp K φ ρ F (.inl a) m w) +
        Finsupp.linearCombination K (fun c => pairOp K φ ρ F (.inl c) (m + n) w) (D.lin a b) + D.const a b m n • w := by
  have h2 : Finsupp.linearCombination K (fun c => pairOp K φ ρ F (.inl c) (m + n) w) (D.lin a b) =
      (Finsupp.linearCombination K (fun c => prod (𝕜 := K) (m + n) (φ c) w.1) (D.lin a b),
        Finsupp.linearCombination K (fun c => prod (𝕜 := K) (m + n) (φ c) w.2) (D.lin a b)) :=
    Prod.ext (map_linComb (LinearMap.fst K B B) _ _) (map_linComb (LinearMap.snd K B B) _ _)
  rw [h2]
  exact Prod.ext (h.comm a b m n w.1) (h.comm a b m n w.2)

/-- The commutator of a current and a letter. -/
private theorem pairOp_inl_inr (a : G) (j : J) (m n : ℤ) (w : B × B) :
    pairOp K φ ρ F (.inl a) m (pairOp K φ ρ F (.inr j) n w) =
      Parity.koszulSign K (D.par a) (ρ.par j) • pairOp K φ ρ F (.inr j) n (pairOp K φ ρ F (.inl a) m w) +
        Finsupp.linearCombination K (fun i => pairOp K φ ρ F (.inr i) (m + n) w) (ρ.act a j) := by
  have h2 : Finsupp.linearCombination K (fun i => pairOp K φ ρ F (.inr i) (m + n) w) (ρ.act a j) =
      (0, Finsupp.linearCombination K (fun i => letterMode ρ F .even i (m + n) w.1) (ρ.act a j) +
        Finsupp.linearCombination K (fun i => letterMode ρ F .odd i (m + n) w.1) (ρ.act a j)) := by
    rw [← linComb_add]
    exact Prod.ext ((map_linComb (LinearMap.fst K B B) _ _).trans (linComb_eq_zero (fun _ => rfl) _))
      (map_linComb (LinearMap.snd K B B) _ _)
  rw [h2]
  refine Prod.ext ?_ ?_
  · change prod (𝕜 := K) m (φ a) 0 = Parity.koszulSign K _ _ • 0 + 0
    rw [map_zero, smul_zero, add_zero]
  · change prod (𝕜 := K) m (φ a) (letterMode ρ F .even j n w.1 + letterMode ρ F .odd j n w.1) =
      Parity.koszulSign K _ _ • (letterMode ρ F .even j n (prod (𝕜 := K) m (φ a) w.1) +
        letterMode ρ F .odd j n (prod (𝕜 := K) m (φ a) w.1)) + (_ + _)
    rw [map_add, comm_letterMode h h0 h1, comm_letterMode h h0 h1, smul_add]
    abel

/-- The commutation relations of the modes of `D.extend ρ` for these operators, on a vector. -/
private theorem pairOp_comm (x y : G ⊕ J) (m n : ℤ) (w : B × B) :
    pairOp K φ ρ F x m (pairOp K φ ρ F y n w) = Parity.koszulSign K ((D.extend ρ).par x) ((D.extend ρ).par y) •
      pairOp K φ ρ F y n (pairOp K φ ρ F x m w) +
        Finsupp.linearCombination K (fun z => pairOp K φ ρ F z (m + n) w) ((D.extend ρ).lin x y) +
          (D.extend ρ).const x y m n • w := by
  rcases x with a | i <;> rcases y with b | j
  · rw [extend_lin_inl_inl, Finsupp.linearCombination_mapDomain]
    exact pairOp_inl_inl h a b m n w
  · rw [extend_lin_inl_inr, Finsupp.linearCombination_mapDomain,
      show (D.extend ρ).const (.inl a) (.inr j) m n = 0 by simp [const, extend], zero_smul, add_zero]
    exact pairOp_inl_inr h h0 h1 a j m n w
  · rw [extend_lin_inr_inl, map_smul, Finsupp.linearCombination_mapDomain,
      show (D.extend ρ).const (.inr i) (.inl b) m n = 0 by simp [const, extend], zero_smul, add_zero]
    have h3 := congrArg (Parity.koszulSign K (D.par b) (ρ.par i) • ·) (pairOp_inl_inr h h0 h1 b i n m w)
    simp only [smul_add, smul_smul, Parity.koszulSign_mul_self, one_smul] at h3
    change _ = Parity.koszulSign K (ρ.par i) (D.par b) • _ + _
    rw [Parity.koszulSign_comm K (ρ.par i), h3, neg_smul, add_comm n m]
    exact (add_neg_cancel_right _ _).symm
  · have h3 : ∀ (i j : J) (m n : ℤ), pairOp K φ ρ F (.inr i) m (pairOp K φ ρ F (.inr j) n w) = 0 := fun i j m n =>
      Prod.ext rfl (map_zero (letterMode ρ F .even i m + letterMode ρ F .odd i m))
    rw [extend_lin_inr_inr, map_zero, show (D.extend ρ).const (.inr i) (.inr j) m n = 0 by simp [const, extend],
      zero_smul, add_zero, add_zero, h3, h3, smul_zero]

/-- These operators satisfy the commutation relations of the modes of `D.extend ρ`. -/
private theorem satisfies_pairOp : ModeAlg.Satisfies (D.extend ρ) (pairOp K φ ρ F) := by
  intro x y m n
  refine LinearMap.ext fun w => (pairOp_comm h h0 h1 x y m n w).trans ?_
  have h2 := map_linComb (LinearMap.applyₗ (R := K) w) (fun z => pairOp K φ ρ F z (m + n)) ((D.extend ρ).lin x y)
  simp only [LinearMap.applyₗ_apply_apply] at h2
  simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, Module.algebraMap_end_apply, h2]

omit h h0 h1 in
/-- **The universal property of the module with letters.** Let `g` be a homomorphism from `Voa D` to `B`, and let `F` be
a linear map from the space of the representation `ρ` to `B`. Suppose that the zero modes of the fields `g(a)` act on
the vectors `F(u)` by `ρ`, and that the positive modes annihilate these vectors. Then there is a linear map from the
algebra with letters to `B` that extends `F` and commutes with the modes of all elements of `Voa D`. -/
theorem exists_letterLift (g : VertexAlgHom K D.Voa B) (ρ : LetterRep D J) {F : (J →₀ K) →ₗ[K] B}
    (h0 : ∀ a u, prod (𝕜 := K) 0 (g (Voa.gen D a)) (F u) = F (Finsupp.linearCombination K (ρ.act a) u))
    (h1 : ∀ a (n : ℕ) u, prod (𝕜 := K) ((n : ℤ) + 1) (g (Voa.gen D a)) (F u) = 0) :
    ∃ L : (D.extend ρ).Voa →ₗ[K] B, (∀ u, L (letterMap ρ u) = F u) ∧
      ∀ (u : D.Voa) (n : ℤ) v, L (prod (𝕜 := K) n (extendHom ρ u) v) = prod (𝕜 := K) n (g u) (L v) := by
  have h := (gen_hasOPE D).map g
  -- the images `F(m_j)` of the basis vectors
  let F₀ : J → B := fun j => F (Finsupp.single j 1)
  have h0' : ∀ a j, prod (𝕜 := K) 0 (g (Voa.gen D a)) (F₀ j) = Finsupp.linearCombination K F₀ (ρ.act a j) :=
    fun a j => by rw [linComb_apply_single, h0, Finsupp.linearCombination_single, one_smul]
  have h1' : ∀ a j (n : ℕ), prod (𝕜 := K) ((n : ℤ) + 1) (g (Voa.gen D a)) (F₀ j) = 0 := fun a j n => h1 a n _
  have h2 : ∀ x (m : ℤ), 0 ≤ m → pairOp K (fun a => g (Voa.gen D a)) ρ F₀ x m (vac (𝕜 := K), 0) = 0 := by
    rintro (a | j) m hm
    · exact Prod.ext (prod_vac_nonneg m _ hm) (map_zero (prod (𝕜 := K) m (g (Voa.gen D a))))
    · refine Prod.ext rfl ?_
      change prod (𝕜 := K) m _ (signMap K B .even (vac (𝕜 := K))) + prod (𝕜 := K) m _
        (signMap K B .odd (vac (𝕜 := K))) = 0
      rw [signMap_of_homog proj_vac, signMap_of_homog proj_vac, map_smul, map_smul, prod_vac_nonneg m _ hm,
        prod_vac_nonneg m _ hm, smul_zero, smul_zero, add_zero]
  let f := Voa.orbitMap (satisfies_pairOp h h0' h1') h2
  refine ⟨LinearMap.snd K B B ∘ₗ f, fun u => LinearMap.congr_fun (Finsupp.lhom_ext' fun j => LinearMap.ext_ring ?_ :
    (LinearMap.snd K B B ∘ₗ f) ∘ₗ letterMap ρ = F) u, fun u n v => intertwine (extendHom ρ) g (fun a n v => ?_) u n v⟩
  · change (f (letterMap ρ (Finsupp.single j 1))).2 = F₀ j
    rw [letterMap_single]
    change (f (Voa.op _ (.inr j) (-1) (Voa.vac _))).2 = _
    rw [Voa.orbitMap_op, Voa.orbitMap_vac]
    change prod (𝕜 := K) (-1) _ (signMap K B .even (vac (𝕜 := K))) + prod (𝕜 := K) (-1) _
      (signMap K B .odd (vac (𝕜 := K))) = F₀ j
    rw [signMap_of_homog proj_vac, signMap_of_homog proj_vac, map_smul, map_smul, prod_vac_neg_one, prod_vac_neg_one,
      Parity.koszulSign_even_left, Parity.koszulSign_even_left, one_smul, one_smul]
    cases ρ.par j
    · exact proj_add _
    · exact (add_comm _ _).trans (proj_add _)
  · rw [extendHom_gen, Voa.prod_gen]
    change (f (Voa.op _ (.inl a) n v)).2 = prod (𝕜 := K) n (g (Voa.gen D a)) (f v).2
    rw [Voa.orbitMap_op]
    rfl

end Letter

/-! ### Images of the letters under homomorphisms -/

section Extend

variable {K G J B : Type*} [CommRing K] [Algebra ℚ K] {D : LinearOPE K G} [AddCommGroup B] [Module K B]
  [VertexSuperAlgebra K B] {φ : G → B} {m : J → B}

/-- **Images of the letters.** Let the vectors `φ a` have the operator products `D`, and let `m_j` be vectors with the
parities of the basis vectors of the representation `ρ`. Suppose that the zero modes of the fields `φ a` act on the
vectors `m_j` by `ρ`, that the positive modes annihilate them, and that their operator products with each other are
regular. Then the family of all these vectors has the operator products of the list with letters. -/
theorem LinearOPE.HasOPE.extend (h : HasOPE D φ) {ρ : LetterRep D J} (hp : ∀ j, proj (𝕜 := K) (ρ.par j) (m j) = m j)
    (h0 : ∀ a j, prod (𝕜 := K) 0 (φ a) (m j) = Finsupp.linearCombination K m (ρ.act a j))
    (h1 : ∀ a j (n : ℕ), prod (𝕜 := K) ((n : ℤ) + 1) (φ a) (m j) = 0)
    (hm : ∀ i j (n : ℕ), prod (𝕜 := K) (n : ℤ) (m i) (m j) = 0) : HasOPE (D.extend ρ) (Sum.elim φ m) := by
  have hl : ∀ l : G →₀ K, Finsupp.linearCombination K (Sum.elim φ m) (l.mapDomain .inl) =
      Finsupp.linearCombination K φ l := fun l => Finsupp.linearCombination_mapDomain ..
  have hr : ∀ l : J →₀ K, Finsupp.linearCombination K (Sum.elim φ m) (l.mapDomain .inr) =
      Finsupp.linearCombination K m l := fun l => Finsupp.linearCombination_mapDomain ..
  -- the products in the other order
  have hsymm : ∀ j a (n : ℕ), prod (𝕜 := K) (n : ℤ) (m j) (φ a) =
      if n = 0 then -(Parity.koszulSign K (D.par a) (ρ.par j) • Finsupp.linearCombination K m (ρ.act a j)) else 0 :=
    fun j a n => by
      rw [← h0]
      refine Cohomology.simple_symm (h.homog a) (hp j) (fun k hk => ?_) n
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
      exact_mod_cast h1 a j k
  have hz : ∀ x : B, x + (0 : K) • vac (𝕜 := K) = x := fun x => by rw [zero_smul, add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (a | j)
    · exact h.homog a
    · exact hp j
  · rintro (a | i) (b | j)
    · rw [extend_lin_inl_inl, hl]; exact h.zero a b
    · rw [extend_lin_inl_inr, hr]; exact (h0 a j).trans (hz _).symm
    · rw [extend_lin_inr_inl, map_smul, hr, neg_smul]
      exact (hsymm i b 0).trans (hz _).symm
    · rw [extend_lin_inr_inr, map_zero]
      exact (hm i j 0).trans (by rw [zero_add]; exact (zero_smul K _).symm)
  · rintro (a | i) (b | j)
    · exact h.one a b
    · exact (h1 a j 0).trans (zero_smul K _).symm
    · exact (hsymm i b 1).trans (zero_smul K _).symm
    · exact (hm i j 1).trans (zero_smul K _).symm
  · rintro (a | i) (b | j) n hn
    · exact h.ge_two a b n hn
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
      exact h1 a j k
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
      exact (hsymm i b k).trans (ite_eq_right (by omega))
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
      exact hm i j k

end Extend

section Zero

variable {K I B : Type*} [Field K] [Algebra ℚ K] [DecidableEq I] {p : I → Parity} [AddCommGroup B] [Module K B]
  [VertexSuperAlgebra K B] {α β : K} {φ : I × I → B}

/-- The zero modes of currents of `𝔤𝔩(I)` satisfy the commutation relations of the matrix units. -/
theorem LinearOPE.HasOPE.satisfies_zeroMode (h : HasOPE (glOPE p α β) φ) :
    Satisfies (glSign K p) (glBracket p) fun x => prod (𝕜 := K) 0 (φ x) := fun x y v => by
  have h1 := h.comm x y 0 0 v
  rw [const_eq_zero_of_nonneg _ _ _ le_rfl le_rfl, zero_smul, add_zero, add_zero] at h1
  exact h1

end Zero

/-! ### Letters in a tensor product -/

section Tensor

variable {K G₁ G₂ J B : Type*} [CommRing K] [Algebra ℚ K] {D₁ : LinearOPE K G₁} {D₂ : LinearOPE K G₂} [AddCommGroup B]
  [Module K B] [VertexSuperAlgebra K B]

/-- **The universal property for a tensor product.** Let `g` be a homomorphism from `Voa D₁ ⊗ Voa D₂` to `B`, and let
`F` be a linear map from the space of a representation `ρ` for `D₁` to `B`. Suppose that the zero modes of the fields
of `D₁` act on the vectors `F(u)` by `ρ`, and that the positive modes of the fields of `D₁` and the nonnegative modes
of the fields of `D₂` annihilate these vectors. Then there is a linear map `L` from the tensor product of the algebra
of `D₁` with letters and of `Voa D₂` to `B` with `L(u ⊗ |0⟩) = F(u)` that commutes with the modes of all elements of
`Voa D₁ ⊗ Voa D₂`. -/
theorem exists_letterLift_tensor (g : VertexAlgHom K (D₁.Voa ⊗[K] D₂.Voa) B) (ρ : LetterRep D₁ J)
    {F : (J →₀ K) →ₗ[K] B} (h0 : ∀ a u, prod (𝕜 := K) 0 (g (Voa.gen D₁ a ⊗ₜ vac (𝕜 := K))) (F u) =
      F (Finsupp.linearCombination K (ρ.act a) u))
    (h1 : ∀ a (n : ℕ) u, prod (𝕜 := K) ((n : ℤ) + 1) (g (Voa.gen D₁ a ⊗ₜ vac (𝕜 := K))) (F u) = 0)
    (h2 : ∀ a (n : ℕ) u, prod (𝕜 := K) (n : ℤ) (g (vac (𝕜 := K) ⊗ₜ Voa.gen D₂ a)) (F u) = 0) :
    ∃ L : (D₁.extend ρ).Voa ⊗[K] D₂.Voa →ₗ[K] B, (∀ u, L (letterMap ρ u ⊗ₜ vac (𝕜 := K)) = F u) ∧
      ∀ (u : D₁.Voa ⊗[K] D₂.Voa) (n : ℤ) v,
        L (prod (𝕜 := K) n (superTensorHom (extendHom ρ) (VertexAlgHom.id _) u) v) = prod (𝕜 := K) n (g u) (L v) := by
  -- the universal property for the union of the two lists
  obtain ⟨L, hL, hL'⟩ := exists_letterLift (g.comp (toTensor D₁ D₂)) (ρ.sumZero D₂) (F := F) (fun x u => by
      change prod (𝕜 := K) 0 (g (toTensor D₁ D₂ _)) (F u) = _
      rcases x with a | a
      · rw [toTensor_inl]; exact h0 a u
      · rw [toTensor_inr]
        exact (h2 a 0 u).trans ((congrArg F (linComb_eq_zero (fun _ => rfl) u)).trans (map_zero F)).symm)
    fun x n u => by
      change prod (𝕜 := K) _ (g (toTensor D₁ D₂ _)) (F u) = _
      rcases x with a | a
      · rw [toTensor_inl]; exact h1 a n u
      · rw [toTensor_inr]; exact_mod_cast h2 a (n + 1) u
  -- the algebra with letters for this list is the tensor product
  let e := LinearEquiv.ofBijective (letterTensorHom ρ D₂).toLinearMap (letterTensorHom_bijective ρ D₂)
  have he : ∀ x, e.symm (letterTensorHom ρ D₂ x) = x := e.symm_apply_apply
  have key : ∀ (x : G₁ ⊕ G₂) (n : ℤ) v, L (e.symm (prod (𝕜 := K) n (letterTensorHom ρ D₂ (Voa.gen _ (.inl x))) v)) =
      prod (𝕜 := K) n (g (toTensor D₁ D₂ (Voa.gen _ x))) (L (e.symm v)) := fun x n v => by
    obtain ⟨v, rfl⟩ := (letterTensorHom_bijective ρ D₂).2 v
    rw [← VertexAlgHom.map_prod, he, he, ← extendHom_gen]
    exact hL' _ n v
  have hl : ∀ u, letterTensorHom ρ D₂ (letterMap (ρ.sumZero D₂) u) = letterMap ρ u ⊗ₜ[K] vac (𝕜 := K) := fun u =>
    LinearMap.congr_fun (Finsupp.lhom_ext' fun j => LinearMap.ext_ring (by
      change letterTensorHom ρ D₂ (letterMap (ρ.sumZero D₂) (Finsupp.single j 1)) =
        letterMap ρ (Finsupp.single j 1) ⊗ₜ[K] vac (𝕜 := K)
      rw [letterMap_single, letterMap_single, letterTensorHom_letter]) : (letterTensorHom ρ D₂).toLinearMap ∘ₗ
        letterMap (ρ.sumZero D₂) = (TensorProduct.mk K _ D₂.Voa).flip (vac (𝕜 := K)) ∘ₗ letterMap ρ) u
  refine ⟨L ∘ₗ e.symm.toLinearMap, fun u => ?_, fun u n v => ?_⟩
  · change L (e.symm _) = _
    rw [← hl, he]
    exact hL u
  · refine intertwine_tensor _ g (fun a n v => ?_) (fun a n v => ?_) u n v
    · have h3 := key (.inl a) n v
      rw [letterTensorHom_inl, toTensor_inl] at h3
      rw [superTensorHom_tmul, extendHom_gen]
      exact h3
    · have h3 := key (.inr a) n v
      rw [letterTensorHom_inr, toTensor_inr] at h3
      rw [superTensorHom_tmul, VertexAlgHom.map_vac]
      exact h3

end Tensor

end W1Infinity.BRST
