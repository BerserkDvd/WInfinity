module

public import VertexAlgebraTools.OperatorProducts.AffineGlAndPairs
public import VertexAlgebraTools.Constructions.Commutants

import Mathlib.Tactic.Ring

/-!
# Sums and restrictions of currents, and their commutants

* `HasOPE.add`: the sum of two commuting families with the same linear part.
* `HasOPE.restrict`: the currents of a block `gl(I') ⊆ gl(I)`.
* `commutant φ`: the vertex subalgebra of the vectors that commute with a family of homogeneous vectors.
* `VGl p Ψ`: the affine vertex superalgebra of `gl(I)` of the level `Ψ`. The form of the currents is
  `κ(x, y) = (Ψ - sdim p) str(xy) + str(x) str(y)`, where `sdim p` is the superdimension
  (`VertexAlgebraTools.Algebra.IndexSigns`). Then `2κ` plus the Killing form is `2Ψ str(xy)` (`isSugawaraForm_glForm` in
  `VertexAlgebraTools.GeneralLinear.Definition`). So there is a Sugawara vector if `Ψ` is a unit, and `Ψ = 0` is the
  critical level.

*Sources.* Commutants of vertex algebras: Frenkel and Zhu, Duke Math. J. 66 (1992), 123; see also Definition 2.9 of Lian
and Linshaw, arXiv:math/0605174.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE
open scoped TensorProduct

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### Commuting vectors -/

section Symmetry

variable {W : Type*} [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]

/-- A mode of a homogeneous vector `k` on `x₍₋₁₎y`, when `k₍ₙ₎x = 0` for `n ≥ 1`. -/
theorem mode_normal {p q : Parity} {k x : W} (hk : proj (𝕜 := R) p k = k) (hx : proj (𝕜 := R) q x = x)
    (h1 : ∀ n : ℕ, n ≠ 0 → prod (𝕜 := R) (n : ℤ) k x = 0) (y : W) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) k (prod (𝕜 := R) (-1) x y) =
      Parity.koszulSign R p q • prod (𝕜 := R) (-1) x (prod (𝕜 := R) (n : ℤ) k y) +
        prod (𝕜 := R) (n - 1 : ℤ) (prod (𝕜 := R) 0 k x) y := by
  have e := borcherds_comm (𝕜 := R) y (n : ℤ) (-1) hk hx
  rw [finiteSum_eq_single 0 fun j hj => by rw [h1 j hj, map_zero, LinearMap.zero_apply, smul_zero],
    genChoose_zero_right, one_smul, Nat.cast_zero, sub_zero, sub_eq_iff_eq_add] at e
  rw [e, add_comm]
  rfl

end Symmetry

namespace LinearOPE

variable {G W : Type*} [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]

/-- The sum of two commuting families with the same parities and the same linear part. -/
theorem HasOPE.add {D D₁ D₂ : LinearOPE R G} {φ ψ : G → W} (h₁ : HasOPE D₁ φ) (h₂ : HasOPE D₂ ψ)
    (hp₁ : D₁.par = D.par) (hp₂ : D₂.par = D.par) (hl₁ : D₁.lin = D.lin) (hl₂ : D₂.lin = D.lin)
    (hs : ∀ a b, D.simple a b = D₁.simple a b + D₂.simple a b)
    (hd : ∀ a b, D.double a b = D₁.double a b + D₂.double a b)
    (hcomm : ∀ a b (n : ℕ), prod (𝕜 := R) (n : ℤ) (φ a) (ψ b) = 0) : HasOPE D fun a => φ a + ψ a := by
  have hcomm' : ∀ a b (n : ℕ), prod (𝕜 := R) (n : ℤ) (ψ b) (φ a) = 0 := fun a b n =>
    super_prod_nonneg_symm (h₁.homog a) (h₂.homog b) (hcomm a b) n
  have key : ∀ a b (n : ℕ), prod (𝕜 := R) (n : ℤ) (φ a + ψ a) (φ b + ψ b) =
      prod (𝕜 := R) (n : ℤ) (φ a) (φ b) + prod (𝕜 := R) (n : ℤ) (ψ a) (ψ b) := fun a b n => by
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hcomm, hcomm', add_zero, zero_add]
  refine ⟨fun a => ?_, fun a b => ?_, fun a b => ?_, fun a b n hn => ?_⟩
  · rw [map_add, ← hp₁, h₁.homog, hp₁, ← hp₂, h₂.homog]
  · have e := key a b 0
    rw [Nat.cast_zero, h₁.zero, h₂.zero, hl₁, hl₂] at e
    rw [e, hs, linComb_add, add_smul]
    abel
  · have e := key a b 1
    rw [Nat.cast_one, h₁.one, h₂.one] at e
    rw [e, hd, add_smul]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) := ⟨n.toNat, by omega⟩
    rw [key, h₁.ge_two a b _ hn, h₂.ge_two a b _ hn, add_zero]

/-! ### Commutants -/

variable (R) in
/-- The vectors that commute with a family of homogeneous vectors. -/
def commutant {p : G → Parity} {φ : G → W} (hφ : ∀ a, proj (𝕜 := R) (p a) (φ a) = φ a) :
    VertexSubalgebra R W :=
  commutantSubalgebra R (insert 0 (Set.range φ)) fun q w hw => by
    rcases hw with rfl | ⟨a, rfl⟩
    · rw [map_zero]; exact Set.mem_insert _ _
    · by_cases e : q = p a
      · rw [e, hφ]; exact Set.mem_insert_of_mem _ ⟨a, rfl⟩
      · rw [proj_eq_zero_of_homog e (hφ a)]; exact Set.mem_insert _ _

/-- A vector belongs to the commutant of the vectors `φ a` if and only if all products `(φ a)₍ₘ₎w`, `m ≥ 0`, vanish.
-/
theorem mem_commutant {p : G → Parity} {φ : G → W} {hφ : ∀ a, proj (𝕜 := R) (p a) (φ a) = φ a} {w : W} :
    w ∈ (commutant R hφ).carrier ↔ ∀ a (n : ℕ), prod (𝕜 := R) (n : ℤ) (φ a) w = 0 := by
  constructor
  · exact fun h a n => h _ (Set.mem_insert_of_mem _ ⟨a, rfl⟩) n
  · rintro h _ (rfl | ⟨a, rfl⟩) n
    · rw [map_zero, LinearMap.zero_apply]
    · exact h a n

/-- A vector commutes with homogeneous vectors `ψ a`, if and only if its image under an injective homomorphism commutes
with their images `φ a`. -/
theorem mem_commutant_of_injective {V : Type*} [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
    {i : VertexAlgHom R V W} (hi : Function.Injective i) {p p' : G → Parity} {φ : G → W} {ψ : G → V}
    (hφ : ∀ a, proj (𝕜 := R) (p a) (φ a) = φ a) (hψ : ∀ a, proj (𝕜 := R) (p' a) (ψ a) = ψ a) (h : ∀ a, i (ψ a) = φ a)
    {y : V} : y ∈ (commutant R hψ).carrier ↔ i y ∈ (commutant R hφ).carrier := by
  rw [mem_commutant, mem_commutant]
  refine forall_congr' fun a => forall_congr' fun n => ?_
  rw [← h, ← i.map_prod]
  exact (map_eq_zero_iff i hi).symm

/-- The commutant of the generators is the commutant of the image of `Voa D`. -/
theorem mem_commutant_iff_lift {D : LinearOPE R G} {φ : G → W} (h : HasOPE D φ) {w : W} :
    w ∈ (commutant R h.homog).carrier ↔ ∀ (v : D.Voa) (n : ℕ), prod (𝕜 := R) (n : ℤ) (h.lift v) w = 0 := by
  rw [mem_commutant]
  refine ⟨fun hw v n => ?_, fun hw a n => by rw [← h.lift_gen]; exact hw _ n⟩
  have key : ∀ (l : List (G × ℤ)) (n : ℕ), prod (𝕜 := R) (n : ℤ) (h.lift (Voa.word D l)) w = 0 := by
    intro l
    induction l with
    | nil =>
      intro n
      rw [Voa.word_nil, ← Voa.vac_eq, VertexAlgHom.map_vac, vac_prod_ne _ _ (by omega)]
    | cons x l ih =>
      intro n
      have h1 : proj (𝕜 := R) (Voa.wordPar D l) (h.lift (Voa.word D l)) = h.lift (Voa.word D l) := by
        rw [← VertexAlgHom.map_proj, Voa.word_homog]
      rw [Voa.word_cons, ← Voa.prod_gen, VertexAlgHom.map_prod, h.lift_gen,
        borcherds_iterate (𝕜 := R) _ _ _ (h.homog _) h1]
      refine finiteSum_eq_zero fun j => ?_
      rw [← Nat.cast_add, ih, hw, map_zero, map_zero, smul_zero, sub_zero, smul_zero]
  have hv : v ∈ Submodule.span R {v | ∃ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) ∧ v = Voa.word D l} :=
    Voa.span_word D ▸ Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨l, -, rfl⟩ := hx; exact key l n
  | zero => rw [map_zero, map_zero, LinearMap.zero_apply]
  | add x y _ _ hx hy => rw [map_add, map_add, LinearMap.add_apply, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, map_smul, LinearMap.smul_apply, hx, smul_zero]

end LinearOPE

/-! ### Currents of `gl(I)` -/

section Gl

variable {I : Type*} [DecidableEq I] {p : I → Parity} {W : Type*} [AddCommGroup W] [Module R W]
  [VertexSuperAlgebra R W]

/-- The currents of a block. -/
theorem LinearOPE.HasOPE.restrict {I' : Type*} [DecidableEq I'] {α β : R} {φ : I × I → W} (h : HasOPE (glOPE p α β) φ)
    {e : I' → I} (he : Function.Injective e) :
    HasOPE (glOPE (p ∘ e) α β) fun x => φ (e x.1, e x.2) where
  homog x := h.homog (e x.1, e x.2)
  zero x y := by
    rw [h.zero]
    change Finsupp.linearCombination R φ (glBracket p _ _) + _ =
      Finsupp.linearCombination R _ (glBracket (p ∘ e) x y) + _
    rw [linComb_glBracket, linComb_glBracket]
    simp only [he.eq_iff, Function.comp_apply]
    rfl
  one x y := by
    rw [h.one]
    simp only [glOPE, strForm, strace, he.eq_iff, Function.comp_apply]
  ge_two x y n hn := h.ge_two _ _ n hn

variable [Fintype I]

/-- **The affine vertex superalgebra `V^Ψ(gl(I))`.** The currents have the form
`κ(x, y) = (Ψ - sdim p) str(xy) + str(x) str(y)`, and `2κ` plus the Killing form is `2Ψ str(xy)`. So the Sugawara vector
exists if `Ψ` is a unit, and `Ψ = 0` is the critical level. The normalization is that of Gaiotto and Rapčák,
arXiv:1703.00982, A.5. -/
abbrev VGl (p : I → Parity) (Ψ : R) : Type _ := AffineGl p (Ψ - sdim R p) 1

end Gl

end VertexAlgebraTools
