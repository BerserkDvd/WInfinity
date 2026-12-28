module

public import W1Infinity.BRST.LeadingPart
public import W1Infinity.BRST.SymbolsAlgebra

/-!
# Linear maps that are determined by creation operators

Let `D` be a list of linear operator products. The vectors of `Voa D` are combinations of words in the creation
operators `a₍ₘ₎`, `m < 0`. So a linear map on `Voa D` is determined by its behaviour under them (`Voa.linearMap_ext`).
If `D` satisfies skew-symmetry and the Jacobi identity (`IsLie D`) and all operator products are multiples of the
vacuum, the vectors of `Voa D` correspond to the polynomials in the creation operators, which supercommute. This is the
case for the list `commOPE R par` without singular operator products. This file constructs linear maps on such spaces.

* `opl D m l`: the operator `l₍ₘ₎` for a linear combination `l` of generators. For the list `commOPE R par` two such
  operators supercommute, if each combination consists of generators of the same parity (`opl_opl`).
* `exists_creationLift`: let `D` satisfy `IsLie D`, let its operator products be multiples of the vacuum, and let
  `t a m` be supercommuting operators on a space `M`. Then there is a linear map `Λ : Voa D → M` with a given value on
  the vacuum and with `Λ(a₍ₘ₎v) = t a m (Λ v)` for `m < 0`. The case of `commOPE R par` is `exists_freeLift`.
* `exists_derivation`: a linear map of the generators extends to a derivation of the polynomials.
* `commOPE_isDegree`: every function on the operators `a₍ₘ₎` defines a grading of the polynomials.
* `exists_diagonal`: for every function `φ` on the multisets of the operators `a₍ₘ₎` there is a linear operator on the
  polynomials that multiplies a monomial by the value of `φ` on its factors.

*Proof.* For the list `commOPE R par` the operators `t a m` for `m < 0`, together with zero for `m ≥ 0`, satisfy the
relations of the mode algebra, and `Λ` is given by the universal property of the vacuum module (`Voa.orbitMap`). For `D`
as in `exists_creationLift` the space `Voa D` is isomorphic to the space for `commOPE R D.par`, such that words
correspond to words (`exists_leading`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.LinearOPE

open W1Infinity.VOA W1Infinity.Algebra

variable {R G : Type*} [CommRing R]

/-! ### Modes of combinations of generators -/

section Modes

/-- The operator `l₍ₘ₎` for a combination `l` of generators. -/
def opl (D : LinearOPE R G) (m : ℤ) : (G →₀ R) →ₗ[R] Module.End R D.Voa :=
  Finsupp.linearCombination R fun c => Voa.op D c m

variable {D : LinearOPE R G}

/-- The operator of a combination, applied to a vector. -/
theorem opl_apply (m : ℤ) (l : G →₀ R) (v : D.Voa) :
    opl D m l v = Finsupp.linearCombination R (fun c => Voa.op D c m v) l :=
  map_linComb (LinearMap.applyₗ (R := R) v) _ _

/-- The operator `l₍ₘ₎` is the mode of the vector that belongs to `l`. -/
theorem opl_eq_prod [Algebra ℚ R] (m : ℤ) (l : G →₀ R) (v : D.Voa) :
    opl D m l v = VertexSuperAlgebra.prod (𝕜 := R) m (Finsupp.linearCombination R (Voa.gen D) l) v := by
  rw [opl_apply]
  refine Eq.symm ((map_linComb ((VertexSuperAlgebra.prod (𝕜 := R) (V := D.Voa) m).flip v) (Voa.gen D) l).trans ?_)
  exact congrArg (Finsupp.linearCombination R · l) (funext fun c => Voa.prod_gen D c m v)

end Modes

/-! ### Polynomials -/

section Free

variable {par : G → Parity}

/-- There are no vacuum terms in the commutators. -/
private theorem commOPE_const (a b : G) (m n : ℤ) : (commOPE R par).const a b m n = 0 := by
  simp [LinearOPE.const, commOPE]

/-- **Every function on the operators `a₍ₘ₎` is a degree** for the polynomials, because these operators supercommute. -/
theorem commOPE_isDegree (δ : G → ℤ → ℤ) : ModeAlg.IsDegree R (commOPE R par) fun a m => ((δ a m : ℤ) : R) where
  lin _ _ _ _ _ h := absurd h (Finset.notMem_empty _)
  const a b l m := by rw [commOPE_const, mul_zero]

/-- All operators supercommute. -/
theorem comm_op_op (a b : G) (m n : ℤ) (v : (commOPE R par).Voa) : Voa.op _ a m (Voa.op _ b n v) =
    Parity.koszulSign R (par a) (par b) • Voa.op _ b n (Voa.op _ a m v) := by
  rw [Voa.op_op, commOPE_const, zero_smul, add_zero]
  exact (congrArg (_ + ·) (map_zero _)).trans (add_zero _)

/-- The commutation of an operator with the modes of a combination of generators of the same parity. -/
theorem op_opl {K G : Type*} [Field K] {par : G → Parity} {q : Parity} {l : G →₀ K} (hl : ∀ y ∈ l.support, par y = q)
    (x : G) (m n : ℤ) (v : (commOPE K par).Voa) :
    Voa.op _ x m (opl _ n l v) = Parity.koszulSign K (par x) q • opl _ n l (Voa.op _ x m v) := by
  rw [opl_apply, opl_apply, map_linComb, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.smul_sum]
  exact Finsupp.sum_congr fun y hy => by rw [comm_op_op, hl y hy, smul_comm]

/-- The modes of two combinations of generators supercommute, if each combination consists of generators of the same
parity. -/
theorem opl_opl {K G : Type*} [Field K] {par : G → Parity} {l l' : G →₀ K} {r r' : Parity}
    (hl : ∀ y ∈ l.support, par y = r) (hl' : ∀ y ∈ l'.support, par y = r') (k m : ℤ) (v : (commOPE K par).Voa) :
    opl _ k l (opl _ m l' v) = Parity.koszulSign K r r' • opl _ m l' (opl _ k l v) := by
  rw [opl_apply, opl_apply k l v, map_linComb, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.smul_sum]
  exact Finsupp.sum_congr fun y hy => by rw [op_opl hl', hl y hy, smul_comm]

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- **Linear maps from polynomials.** Supercommuting operators `t a m`, `m < 0`, on a space `M` and a vector `v₀`
define a linear map `Λ` with `|0⟩ ↦ v₀` and `a₍ₘ₎v ↦ t a m (Λ v)` for `m < 0`. -/
theorem exists_freeLift (t : G → ℤ → Module.End R M) (ht : ∀ a b m n, m < 0 → n < 0 → ∀ v,
      t a m (t b n v) = Parity.koszulSign R (par a) (par b) • t b n (t a m v)) (v₀ : M) :
    ∃ Λ : (commOPE R par).Voa →ₗ[R] M, Λ (Voa.vac _) = v₀ ∧
      ∀ a m v, m < 0 → Λ (Voa.op _ a m v) = t a m (Λ v) := by
  let f : G → ℤ → Module.End R M := fun a m => if m < 0 then t a m else 0
  have hf : ModeAlg.Satisfies (commOPE R par) f := by
    intro a b m n
    rw [commOPE_const, map_zero, add_zero]
    refine Eq.trans ?_ ((congrArg (_ + ·) (map_zero _)).trans (add_zero _)).symm
    by_cases hm : m < 0 <;> by_cases hn : n < 0
    · simp only [f, hm, hn, ite_true]
      exact LinearMap.ext fun v => ht a b m n hm hn v
    · simp [f, hn]
    · simp [f, hm]
    · simp [f, hm]
  refine ⟨Voa.orbitMap hf (v₀ := v₀) fun a m hm => ?_, Voa.orbitMap_vac _ _, fun a m v hm => ?_⟩
  · exact congrArg (fun z : Module.End R M => z v₀) (ite_eq_right (not_lt.mpr hm))
  · exact (Voa.orbitMap_op _ _ a m v).trans (congrArg (fun z : Module.End R M => z _) (ite_eq_left hm))

/-- **Diagonal operators on the polynomials.** Let `φ` be a function on the finite multisets of pairs `(a, m)`. There is
a linear operator that multiplies every monomial `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎|0⟩` by the value of `φ` on the multiset of the pairs
`(aᵢ, mᵢ)`. -/
theorem exists_diagonal (φ : Multiset (G × ℤ) → R) :
    ∃ T : Module.End R (commOPE R par).Voa, ∀ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) →
      T (Voa.word _ l) = φ l • Voa.word _ l := by
  let S := (commOPE R par).Voa
  -- the polynomials with the grading by the multisets of the pairs `(a, m)`
  let t : G → ℤ → Module.End R (Multiset (G × ℤ) →₀ S) := fun a m =>
    Finsupp.lsum ℕ fun μ => Finsupp.lsingle ((a, m) ::ₘ μ) ∘ₗ Voa.op _ a m
  have ht' : ∀ a m μ (s : S), t a m (Finsupp.single μ s) = Finsupp.single ((a, m) ::ₘ μ) (Voa.op _ a m s) :=
    fun a m μ s => by rw [Finsupp.lsum_single]; rfl
  obtain ⟨Λ, h1, h2⟩ := exists_freeLift (par := par) t (fun a b l m _ _ z => by
    induction z using Finsupp.induction_linear with
    | zero => simp only [map_zero, smul_zero]
    | add z z' h h' => rw [map_add, map_add, h, h', map_add, map_add, smul_add]
    | single μ s => rw [ht', ht', ht', ht', comm_op_op, Multiset.cons_swap, Finsupp.smul_single])
    (Finsupp.single 0 (Voa.vac _))
  have h3 : ∀ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) →
      Λ (Voa.word _ l) = Finsupp.single (l : Multiset (G × ℤ)) (Voa.word _ l) := by
    intro l
    induction l with
    | nil => exact fun _ => h1
    | cons x l ih =>
      intro hl
      obtain ⟨hx, hl'⟩ := List.forall_mem_cons.mp hl
      rw [Voa.word_cons, h2 _ _ _ hx, ih hl', ht']
      rfl
  refine ⟨(Finsupp.lsum ℕ fun μ => φ μ • LinearMap.id) ∘ₗ Λ, fun l hl => ?_⟩
  rw [LinearMap.comp_apply, h3 l hl, Finsupp.lsum_single]
  rfl

end Free

/-! ### Operator products that are multiples of the vacuum -/

section Lift

variable [Algebra ℚ R] {D : LinearOPE R G} {M : Type*} [AddCommGroup M] [Module R M]

/-- **Linear maps from a system of free fields.** Let `D` satisfy skew-symmetry and the Jacobi identity (`IsLie D`), and
let its operator products be multiples of the vacuum. Supercommuting operators `t a m`, `m < 0`, on a space `M` and a
vector `v₀` define a linear map `Λ` with `|0⟩ ↦ v₀` and `a₍ₘ₎v ↦ t a m (Λ v)` for `m < 0`. -/
theorem exists_creationLift (h : IsLie D) (hD : ∀ a b, D.lin a b = 0) (t : G → ℤ → Module.End R M)
    (ht : ∀ a b m n, m < 0 → n < 0 → ∀ v, t a m (t b n v) = D.sg a b • t b n (t a m v)) (v₀ : M) :
    ∃ Λ : D.Voa →ₗ[R] M, Λ (Voa.vac _) = v₀ ∧ ∀ a m v, m < 0 → Λ (Voa.op _ a m v) = t a m (Λ v) := by
  -- all generators belong to one block, so words correspond to words
  have B : Blocks D (commOPE R D.par) (fun _ => 1) id :=
    ⟨fun _ _ h => absurd h one_ne_zero, fun a b _ _ => hD a b, fun _ _ => rfl, fun _ _ => rfl, fun _ h _ => h,
      Function.injective_id.injOn⟩
  obtain ⟨Λ₁, h₁⟩ := exists_leading h (commOPE_isLie D.par) B
  have hw : ∀ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) → Λ₁ (Voa.word D l) = Voa.word _ l := fun l hl => by
    have h2 := h₁.word l ⟨fun x hx => ⟨hl x hx, one_ne_zero⟩, by simp⟩
    rwa [List.map_id] at h2
  obtain ⟨Λ₂, h2, h3⟩ := exists_freeLift t ht v₀
  refine ⟨Λ₂ ∘ₗ Λ₁, ?_, fun a m v hm => ?_⟩
  · exact (congrArg Λ₂ (hw [] (by simp))).trans h2
  · -- the two sides are linear in `v`, and agree on words
    have hv : v ∈ Submodule.span R {v | ∃ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) ∧ v = Voa.word D l} :=
      Voa.span_word D ▸ Submodule.mem_top
    refine LinearMap.mem_eqLocus.mp ((Submodule.span_le (p := LinearMap.eqLocus ((Λ₂ ∘ₗ Λ₁) ∘ₗ Voa.op D a m)
      (t a m ∘ₗ Λ₂ ∘ₗ Λ₁))).mpr ?_ hv)
    rintro _ ⟨l, hl, rfl⟩
    change Λ₂ (Λ₁ (Voa.word D ((a, m) :: l))) = t a m (Λ₂ (Λ₁ (Voa.word D l)))
    rw [hw _ (List.forall_mem_cons.mpr ⟨hm, hl⟩), hw l hl]
    exact h3 a m _ hm

end Lift

/-! ### Derivations of polynomials -/

/-- **Derivations.** Let `A` be a linear map of the generators that changes the parity by `π`. It extends to an operator
`δ` on polynomials with `δ|0⟩ = 0` and `δ(b₍ₘ₎v) = (-1)^{π|b|} b₍ₘ₎(δv) + (A b)₍ₘ₎v`. -/
theorem exists_derivation [Algebra ℚ R] {par : G → Parity} (A : G → G →₀ R) (π : Parity)
    (hA : ∀ b, ∀ c ∈ (A b).support, par c = π + par b) :
    ∃ δ : Module.End R (commOPE R par).Voa, δ (Voa.vac _) = 0 ∧ ∀ b m v, m < 0 →
      δ (Voa.op _ b m v) = Parity.koszulSign R π (par b) • Voa.op _ b m (δ v) +
        Finsupp.linearCombination R (fun c => Voa.op _ c m v) (A b) := by
  have hA' : ∀ b, ∀ c ∈ (A b).support, par c = par b + π := fun b c hc => (hA b c hc).trans (Parity.add_comm _ _)
  have h := isDerivation_letterDer hA'
  refine ⟨letterDer par π A, h.vac, fun b m v _ => ?_⟩
  rw [h.op, letterDer_gen hA', add_comm, ← opl_apply, opl_eq_prod]
  rfl

end W1Infinity.BRST.LinearOPE
