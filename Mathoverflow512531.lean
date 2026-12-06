module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Rat.Floor

@[expose] public section

/-!
# Properties of the Numerical Semigroup of Very Ample Multiples of an Ample Divisor

For an ample invertible sheaf `L` on an integral proper (hence projective) scheme `X` over a
field `k`, consider the subset

  `S_va(X, L) = {0} union {m >= 1 | L^{tensor m} is very ample}`

of `N`, together with the companion subset `S_gg(X, L)` of positive multiples for which
`L^{tensor m}` is finitely globally generated. MathOverflow Question 512531 (asked by Tuong Le on
June 22, 2026) asks which numerical semigroups arise as `S_va(X, L)` (for instance, whether
`<2, 5>` is realizable, or whether `S_va(X, L)` satisfies additional structural constraints beyond
being a numerical semigroup).

We give a complete unconditional characterization over every field `k` of arbitrary characteristic:
a subset `S` of `N` equals `S_va(X, L)` for some ample invertible sheaf `L` on an integral proper
scheme `X` over `k` if and only if `S` is a numerical semigroup (contains `0`, is closed under
addition, and has finite complement in `N`). Moreover, every numerical semigroup `S` is realized
simultaneously as `S_va(X, L) = S_gg(X, L) = S` on a geometrically integral projective curve `X` of
geometric genus `0` with a `k`-rational point, and hence realizability is independent of the base
field `k` (including all finite fields).

The file is organized into five sections:
1. Numerical and ordinary numerical semigroups (`IsNumericalSemigroup`,
   `IsOrdinaryNumericalSemigroup`), projective space `P^n_k = Proj k[X_0, ..., X_n]`, the Serre
   twisting sheaf `O(1)`, invertible sheaves, tensor powers, finite global generation, very
   ampleness, and ampleness over `Spec k`, together with an internal Cech cocycle calculus.
2. General structural laws: the Segre embedding `P^m_k x_k P^n_k -> P^{(m+1)(n+1)-1}_k`,
   finiteness of the complement of `S_gg(X, L)` and `S_va(X, L)` for ample `L` (making both sets
   numerical semigroups with `S_va` contained in `S_gg` contained in `S_eff`), properness from
   ampleness, exact evaluations on `P^n_k`, `P^m_k x_k P^n_k`, and finite `k`-schemes, and the
   fiber-product identity
   `S_va(X_1 x_k X_2, L_1 boxtimes L_2) = S_va(X_1, L_1) inter S_va(X_2, L_2)`.
3. Combinatorial Apery-pinch generator theory (`pinchSlice`, `IsPinchVeryAmple`) constructing, for
   every numerical semigroup `S`, a companion numerical semigroup `S_2` and degree `a >= 1` such
   that `IsPinchVeryAmple N S_2 a m` and `a * m in S_2` both recover `m in S` for every `m >= 1`.
4. Scheme-theoretic construction of the two-point pinched monomial curve `X(S_1, S_2)` by gluing
   `Spec k[S_1]` and `Spec k[S_2]` along `Spec k[t, t^{-1}]`, computation of the exact effective,
   global-generation, and very-ample semigroups of its cocycle line bundles `L_a`, proofs of the
   main classification theorems (`realizable_veryAmpleSemigroup_iff`,
   `realizable_simultaneous_semigroup_iff`, `realizable_base_field_independent`, and
   `exists_realization_product_projectiveSpace`), explicit low-degree examples including the
   cuspidal rational quartic `X(N, <3, 4>)` and `<2, 5>` (at `(a, S_2) = (2, <3, 4>)` and minimal
   simultaneous degree `(a, S_2) = (5, <4, 9, 10>)`), and non-normality of `k[S]` for proper `S`.
5. Combinatorial lattice-polytope classification establishing the sharp normal versus non-normal
   toric dichotomy: monotonicity of very ample dilates, the general Ewald-Wessels bound
   `m >= max(1, d - 1)` in all dimensions `d` (giving `S_va(P) = N` for `d <= 2` and for all smooth
   polytopes), the terminal lattice `(c + 1)`-simplices `P_c` (`c >= 1`) with exact semigroup
   `S_va(P_c) = {0} union Z_{>= c}`, and exact characterization of normal projective toric
   very-ample semigroups in dimension `d` as `{0} union Z_{>= c}` with `1 <= c <= max(1, d - 1)`
   (and across all dimensions as the ordinary numerical semigroups).
-/

namespace Mathoverflow512531

universe u v

/-! ## Section 1: Numerical semigroups, projective space, and invertible sheaves -/

/-- A subset `S` of `N` is a numerical semigroup if it contains `0`, is closed under addition, and
has finite complement in `N`. -/
def IsNumericalSemigroup (S : Set ℕ) : Prop :=
  0 ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) ∧ Sᶜ.Finite

/-- A subset `S` of `N` is an ordinary (half-line) numerical semigroup if
`S = {0} U {m : N | c <= m}` for some positive integer `c`. -/
def IsOrdinaryNumericalSemigroup (S : Set ℕ) : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ S = {0} ∪ {m : ℕ | c ≤ m}

/-- Standard total-degree grading on the polynomial ring `k[X_0, ..., X_n]`. -/
noncomputable abbrev polyGrading (k : Type u) [CommRing k] (n : ℕ) :
    ℕ → Submodule k (MvPolynomial (Fin (n + 1)) k) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

open AlgebraicGeometry in
/-- Projective `n`-space `P^n_k = Proj k[X_0, ..., X_n]` over a commutative ring `k`. -/
noncomputable def projectiveSpace (k : Type u) [CommRing k] (n : ℕ) : Scheme.{u} :=
  @Proj _ _ _ _ _ (polyGrading k n) MvPolynomial.gradedAlgebra

open AlgebraicGeometry CategoryTheory in
/-- Canonical structure morphism `P^n_k -> Spec k`. -/
noncomputable def projectiveSpaceToSpec (k : Type u) [CommRing k] (n : ℕ) :
    projectiveSpace k n ⟶ Spec (.of k) :=
  let _ : GradedAlgebra (polyGrading k n) := MvPolynomial.gradedAlgebra
  Proj.toSpecZero (polyGrading k n) ≫ Spec.map (CommRingCat.ofHom
    { toFun := fun r => ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C (Fin (n + 1)) r⟩
      map_one' := Subtype.ext MvPolynomial.C_1
      map_mul' := fun _ _ => Subtype.ext MvPolynomial.C_mul
      map_zero' := Subtype.ext MvPolynomial.C_0
      map_add' := fun _ _ => Subtype.ext MvPolynomial.C_add })

/-- Prime-complement submonoid in `k[X_0, ..., X_n]` at a point `x` in `P^n_k`. -/
noncomputable abbrev serreSubmonoid (k : Type u) [CommRing k] (n : ℕ)
    (x : projectiveSpace k n) : Submonoid (MvPolynomial (Fin (n + 1)) k) :=
  let _ : GradedAlgebra (polyGrading k n) := MvPolynomial.gradedAlgebra
  @Ideal.primeCompl _ _ x.asHomogeneousIdeal.toIdeal x.isPrime

/-- Stalk-wise homogeneous degree-`1` fraction predicate defining `O(1)` on an open subset `U` of
`P^n_k`. -/
def IsSerreTwistOneSection (k : Type u) [CommRing k] (n : ℕ) (U : (projectiveSpace k n).Opens)
    (s : ∀ x : U, Localization (serreSubmonoid k n x.1)) : Prop :=
  ∀ x : U, ∃ (V : (projectiveSpace k n).Opens) (_ : x.1 ∈ V) (hVU : V ≤ U) (d : ℕ)
    (r t : MvPolynomial (Fin (n + 1)) k) (ht : ∀ y : V, t ∈ serreSubmonoid k n y.1),
    r.IsHomogeneous (d + 1) ∧ t.IsHomogeneous d ∧
    ∀ y : V, s ⟨y.1, hVU y.2⟩ = Localization.mk r ⟨t, ht y⟩

/-- Additive subgroup of homogeneous degree-`1` fractions over an open subset `U` of `P^n_k`. -/
noncomputable def serreTwistOneAddSubgroup (k : Type u) [CommRing k] (n : ℕ)
    (U : (projectiveSpace k n).Opens) :
    AddSubgroup (∀ x : U, Localization (serreSubmonoid k n x.1)) where
  carrier := {s | IsSerreTwistOneSection k n U s}
  zero_mem' x := ⟨U, x.2, le_rfl, 0, 0, 1, fun y => (serreSubmonoid k n y.1).one_mem,
    MvPolynomial.isHomogeneous_zero (Fin (n + 1)) k 1,
    MvPolynomial.isHomogeneous_one (Fin (n + 1)) k, fun _ => (Localization.mk_zero _).symm⟩
  add_mem' {_ _} ha hb x :=
    let ⟨V₁, hx₁, h₁, d₁, r₁, t₁, ht₁, hr₁, htd₁, he₁⟩ := ha x
    let ⟨V₂, hx₂, _, d₂, r₂, t₂, ht₂, hr₂, htd₂, he₂⟩ := hb x
    ⟨V₁ ⊓ V₂, ⟨hx₁, hx₂⟩, inf_le_left.trans h₁, d₁ + d₂, t₂ * r₁ + t₁ * r₂, t₁ * t₂,
      fun y => (serreSubmonoid k n y.1).mul_mem (ht₁ ⟨y.1, y.2.1⟩) (ht₂ ⟨y.1, y.2.2⟩),
      (add_assoc d₁ d₂ 1 ▸ (add_comm d₂ d₁ ▸ htd₂.mul hr₁ : (t₂ * r₁).IsHomogeneous
        (d₁ + d₂ + 1))).add (add_assoc d₁ d₂ 1 ▸ htd₁.mul hr₂), htd₁.mul htd₂, fun y =>
        let s₁ : serreSubmonoid k n y.1 := ⟨t₁, ht₁ ⟨y.1, y.2.1⟩⟩
        let s₂ : serreSubmonoid k n y.1 := ⟨t₂, ht₂ ⟨y.1, y.2.2⟩⟩
        ((congrArg₂ HAdd.hAdd (he₁ ⟨y.1, y.2.1⟩) (he₂ ⟨y.1, y.2.2⟩)).trans
          (Localization.add_mk r₁ s₁ r₂ s₂)).trans
          (congrArg (fun z => Localization.mk z (s₁ * s₂)) (add_comm _ _))⟩
  neg_mem' {_} ha x :=
    let ⟨V, hx, h, d, r, t, ht, hr, htd, he⟩ := ha x
    ⟨V, hx, h, d, -r, t, ht, hr.neg, htd, fun y => (congrArg Neg.neg (he y)).trans
      (Localization.neg_mk r (⟨t, ht y⟩ : serreSubmonoid k n y.1))⟩

open AlgebraicGeometry CategoryTheory Opposite in
/-- Presheaf of abelian groups of homogeneous degree-`1` fractions on `P^n_k`. -/
noncomputable def serreTwistOneAbPresheaf (k : Type u) [CommRing k] (n : ℕ) :
    (projectiveSpace k n).Opensᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (serreTwistOneAddSubgroup k n U.unop)
  map {U V} i := AddCommGrpCat.ofHom
    { toFun := fun (s : serreTwistOneAddSubgroup k n U.unop) =>
        (⟨fun x => s.1 (i.unop x), fun x =>
          let ⟨W, hxW, _, d, r, t, ht, hr, htd, he⟩ :=
            (s.2 : IsSerreTwistOneSection k n U.unop s.1) (i.unop x)
          ⟨V.unop ⊓ W, ⟨x.2, hxW⟩, inf_le_left, d, r, t, fun y => ht ⟨y.1, y.2.2⟩, hr, htd,
            fun y => he ⟨y.1, y.2.2⟩⟩⟩ : serreTwistOneAddSubgroup k n V.unop)
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  map_id _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => Subtype.ext rfl)
  map_comp _ _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => Subtype.ext rfl)

open AlgebraicGeometry CategoryTheory Opposite in
/-- Presheaf of `O_{P^n_k}`-modules of homogeneous degree-`1` fractions on `P^n_k`. -/
noncomputable def serreTwistOnePresheaf (k : Type u) [CommRing k] (n : ℕ) :
    (projectiveSpace k n).PresheafOfModules :=
  let _ : GradedAlgebra (polyGrading k n) := MvPolynomial.gradedAlgebra
  let _ (U : (projectiveSpace k n).Opensᵒᵖ) :
      Module ((projectiveSpace k n).ringCatSheaf.obj.obj U)
        ((serreTwistOneAbPresheaf k n).obj U) :=
    { smul := fun (c : Γ(projectiveSpace k n, U.unop))
          (a : serreTwistOneAddSubgroup k n U.unop) =>
        (⟨fun y => HomogeneousLocalization.val (c.1 y) * a.1 y, fun y =>
          Exists.elim (c.2 y) fun V₁ hV₁ => Exists.elim hV₁ fun hx₁ hV₁' =>
          Exists.elim hV₁' fun _ hi₁ => Exists.elim hi₁ fun d₁ hd₁ =>
          Exists.elim hd₁ fun r₁ hr₁' => Exists.elim hr₁' fun t₁ ht₁' =>
          Exists.elim ht₁' fun ht₁ he₁ => Exists.elim (a.2 y) fun V₂ hV₂ =>
          Exists.elim hV₂ fun hx₂ hV₂' => Exists.elim hV₂' fun h₂ hh₂ =>
          Exists.elim hh₂ fun d₂ hd₂ => Exists.elim hd₂ fun r₂ hr₂' =>
          Exists.elim hr₂' fun t₂ ht₂' => Exists.elim ht₂' fun ht₂ hrest =>
          ⟨V₁ ⊓ V₂, ⟨hx₁, hx₂⟩, inf_le_right.trans h₂, d₁ + d₂, r₁.1 * r₂, t₁.1 * t₂,
            fun z => (serreSubmonoid k n z.1).mul_mem (ht₁ ⟨z.1, z.2.1⟩) (ht₂ ⟨z.1, z.2.2⟩),
            add_assoc d₁ d₂ 1 ▸ r₁.2.mul hrest.1, t₁.2.mul hrest.2.1, fun z =>
              let s₁ : serreSubmonoid k n z.1 := ⟨t₁.1, ht₁ ⟨z.1, z.2.1⟩⟩
              let s₂ : serreSubmonoid k n z.1 := ⟨t₂, ht₂ ⟨z.1, z.2.2⟩⟩
              have hc : HomogeneousLocalization.val (c.1 ⟨z.1, h₂ z.2.2⟩) =
                  Localization.mk r₁.1 s₁ :=
                (congrArg HomogeneousLocalization.val (he₁ ⟨z.1, z.2.1⟩)).trans
                  (HomogeneousLocalization.val_mk _)
              (congrArg₂ HMul.hMul hc (hrest.2.2 ⟨z.1, z.2.2⟩)).trans
                (Localization.mk_mul r₁.1 r₂ s₁ s₂)⟩⟩ :
          serreTwistOneAddSubgroup k n U.unop)
      one_smul := fun _ => Subtype.ext (funext fun _ =>
        (congrArg (· * _) HomogeneousLocalization.val_one).trans (one_mul _))
      mul_smul := fun _ _ _ => Subtype.ext (funext fun _ =>
        (congrArg (· * _) (HomogeneousLocalization.val_mul _ _)).trans (mul_assoc _ _ _))
      smul_zero := fun _ => Subtype.ext (funext fun _ => mul_zero _)
      smul_add := fun _ _ _ => Subtype.ext (funext fun _ => mul_add _ _ _)
      add_smul := fun _ _ _ => Subtype.ext (funext fun _ =>
        (congrArg (· * _) (HomogeneousLocalization.val_add _ _)).trans (add_mul _ _ _))
      zero_smul := fun _ => Subtype.ext (funext fun _ =>
        (congrArg (· * _) HomogeneousLocalization.val_zero).trans (zero_mul _)) }
  PresheafOfModules.ofPresheaf (serreTwistOneAbPresheaf k n) (fun _ _ _ _ _ => Subtype.ext rfl)

open AlgebraicGeometry CategoryTheory in
/-- The Serre twisting sheaf `O(1)` on `P^n_k = Proj k[X_0, ..., X_n]`. -/
noncomputable def serreTwistOne (k : Type u) [CommRing k] (n : ℕ) :
    (projectiveSpace k n).Modules :=
  (PresheafOfModules.sheafification (𝟙 (projectiveSpace k n).ringCatSheaf.obj)).obj
    (serreTwistOnePresheaf k n)

open AlgebraicGeometry CategoryTheory in
/-- An `O_X`-module `L` on a scheme `X` is invertible if every point of `X` has an open
neighborhood `U` over which `L|_U` is isomorphic to `O_U`. -/
def IsInvertibleSheaf {X : Scheme.{u}} (L : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj L ≅
      SheafOfModules.unit U.toScheme.ringCatSheaf)

open AlgebraicGeometry CategoryTheory in
/-- Tensor product of two `O_X`-modules `L` and `M` on a scheme `X`. -/
noncomputable def tensorSheaf {X : Scheme.{u}} (L M : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := X.presheaf) L.val M.val)

open AlgebraicGeometry CategoryTheory in
/-- The `m`-th tensor power `L^{\otimes m}` of an `O_X`-module `L` (`L^{\otimes 0} = O_X`). -/
noncomputable def tensorPower {X : Scheme.{u}} (L : X.Modules) : ℕ → X.Modules
  | 0 => SheafOfModules.unit X.ringCatSheaf
  | m + 1 => tensorSheaf (tensorPower L m) L

open AlgebraicGeometry CategoryTheory in
/-- An `O_X`-module `L` is finitely globally generated (base-point-free via a finite system of
global sections) if there is a finite family of morphisms `s_i : O_X -> L` such that every point
`x` in `X` admits an open neighborhood `U` and an index `i` over which `s_i|_U : O_U -> L|_U` is an
isomorphism. -/
def IsFinitelyGloballyGenerated {X : Scheme.{u}} (L : X.Modules) : Prop :=
  ∃ (n : ℕ) (s : Fin n → (SheafOfModules.unit X.ringCatSheaf ⟶ L)),
    ∀ x : X, ∃ (i : Fin n) (U : X.Opens), x ∈ U ∧
      IsIso ((Scheme.Modules.restrictFunctor U.ι).map (s i))

open AlgebraicGeometry CategoryTheory in
/-- An `O_X`-module `L` on a `k`-scheme `p : X -> Spec k` is very ample over `k` if there exists a
closed immersion `j : X -> P^n_k` over `Spec k` for some `n : N` with pullback of `O(1)`
isomorphic to `L`. -/
def IsVeryAmpleOver (k : Type u) [CommRing k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    (L : X.Modules) : Prop :=
  ∃ (n : ℕ) (ι : X ⟶ projectiveSpace k n), ι ≫ projectiveSpaceToSpec k n = p ∧
    IsClosedImmersion ι ∧ Nonempty ((Scheme.Modules.pullback ι).obj (serreTwistOne k n) ≅ L)

open AlgebraicGeometry CategoryTheory in
/-- An `O_X`-module `L` on a proper `k`-scheme `p : X -> Spec k` is ample over `k` if it is
invertible and some positive tensor power `L^{\otimes m}` is very ample over `k`. -/
def IsAmpleOver (k : Type u) [CommRing k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    (L : X.Modules) : Prop :=
  IsInvertibleSheaf L ∧ ∃ m : ℕ, 0 < m ∧ IsVeryAmpleOver k p (tensorPower L m)

open AlgebraicGeometry CategoryTheory in
/-- The set `{0} U {m >= 1 | L^{\otimes m} is very ample over k}` of very ample multiples of `L`
together with `0`. -/
def veryAmpleSemigroup (k : Type u) [CommRing k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    (L : X.Modules) : Set ℕ :=
  {0} ∪ {m : ℕ | 0 < m ∧ IsVeryAmpleOver k p (tensorPower L m)}

open AlgebraicGeometry in
/-- The set `{0} U {m >= 1 | L^{\otimes m} is finitely globally generated}` of base-point-free
multiples of `L` together with `0`. -/
def globallyGeneratedSemigroup {X : Scheme.{u}} (L : X.Modules) : Set ℕ :=
  {0} ∪ {m : ℕ | 0 < m ∧ IsFinitelyGloballyGenerated (tensorPower L m)}

open AlgebraicGeometry Opposite in
/-- The set `{0} U {m >= 1 | H^0(X, L^{\otimes m}) is nonzero}` of effective multiples of `L`
together with `0`. -/
def effectiveSemigroup {X : Scheme.{u}} (L : X.Modules) : Set ℕ :=
  {0} ∪ {m : ℕ | 0 < m ∧ ∃ s : ((tensorPower L m).val.obj (op ⊤)), s ≠ 0}

section S1
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
private theorem sfext {α : Type*} {β : α → Type*} {p : (∀ a, β a) → Prop} {x y : Subtype p}
    (h : ∀ a, x.1 a = y.1 a) : x = y := Subtype.ext (funext h)
private theorem cr_hi {A B : CommRingCat.{u}} (e : A ≅ B) (x : A) : e.inv (e.hom x) = x := by
  change (e.hom ≫ e.inv) x = x; rw [e.hom_inv_id]; rfl
private theorem cr_ih {A B : CommRingCat.{u}} (e : A ≅ B) (x : B) : e.hom (e.inv x) = x :=
  cr_hi e.symm x
private def xRes {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom
private theorem xRes_apply {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) (r : Γ(X, U)) :
    xRes h r = X.presheaf.map (homOfLE h).op r := rfl
private theorem xRes_id {X : Scheme.{u}} {U : X.Opens} (r : Γ(X, U)) : xRes (le_refl U) r = r := by
  change X.presheaf.map (𝟙 (op U)) r = r; rw [X.presheaf.map_id]; rfl
private theorem xRes_comp {X : Scheme.{u}} {U V W : X.Opens} (hWV : W ≤ V) (hVU : V ≤ U)
    (r : Γ(X, U)) : xRes hWV (xRes hVU r) = xRes (hWV.trans hVU) r := by
  change (X.presheaf.map (homOfLE hVU).op ≫ X.presheaf.map (homOfLE hWV).op) r = _
  rw [← X.presheaf.map_comp]; rfl
private theorem xRes_eq_of_cover {X : Scheme.{u}} {W : X.Opens} {ι : Type*} (V : ι → X.Opens)
    (hVW : ∀ i, V i ≤ W) (hcov : ⨆ i, V i = W) {a b : Γ(X, W)}
    (h : ∀ i, xRes (hVW i) a = xRes (hVW i) b) : a = b := by
  obtain ⟨_, _, hu⟩ := TopCat.Presheaf.IsSheaf.isSheafUniqueGluing X.sheaf.2 V
    (fun i => xRes (hVW i) a) fun i j => by
      change xRes inf_le_left (xRes (hVW i) a) = xRes inf_le_right (xRes (hVW j) a)
      rw [xRes_comp, xRes_comp]
  have ha : xRes (le_of_eq hcov) a = xRes (le_of_eq hcov) b :=
    (hu _ fun i => xRes_comp (le_iSup V i) (le_of_eq hcov) a).trans
      (hu _ fun i => (xRes_comp (le_iSup V i) (le_of_eq hcov) b).trans (h i).symm).symm
  simpa only [xRes_comp, xRes_id] using congrArg (xRes (le_of_eq hcov.symm)) ha
private theorem xRes_glue {X : Scheme.{u}} {W : X.Opens} {ι : Type*} (V : ι → X.Opens)
    (hVW : ∀ i, V i ≤ W) (hcov : ⨆ i, V i = W) (sf : ∀ i, Γ(X, V i))
    (hc : ∀ i j, xRes (inf_le_left : V i ⊓ V j ≤ V i) (sf i) = xRes inf_le_right (sf j)) :
    ∃! s : Γ(X, W), ∀ i, xRes (hVW i) s = sf i := by
  obtain ⟨s₀, hs₀, _⟩ := TopCat.Presheaf.IsSheaf.isSheafUniqueGluing X.sheaf.2 V sf hc
  exact ⟨xRes (le_of_eq hcov.symm) s₀, fun i => (xRes_comp _ _ s₀).trans (hs₀ i), fun _ hs' =>
    xRes_eq_of_cover V hVW hcov fun i => (hs' i).trans ((hs₀ i).symm.trans (xRes_comp _ _ s₀).symm)⟩
private theorem xRes_infCov {X : Scheme.{u}} (W : X.Opens) {ι : Type*} (U : ι → X.Opens)
    (hU : ⨆ i, U i = ⊤) : (⨆ i, W ⊓ U i) = W :=
  le_antisymm (iSup_le fun _ => inf_le_left) fun x hx =>
    let ⟨i, hi⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ i, U i from hU.symm ▸ trivial)
    Opens.mem_iSup.mpr ⟨i, hx, hi⟩
private theorem mMap_comp {X : Scheme.{u}} (L : X.Modules) {V₁ V₂ V₃ : X.Opens} (h₁ : V₂ ≤ V₁)
    (h₂ : V₃ ≤ V₂) (a : L.val.obj (op V₁)) :
    (L.val.map (homOfLE h₂).op (L.val.map (homOfLE h₁).op a) : L.val.obj (op V₃)) =
      L.val.map (homOfLE (h₂.trans h₁)).op a := by
  change (L.presheaf.map _ ≫ L.presheaf.map _) a = _; rw [← L.presheaf.map_comp]; rfl
private theorem mMap_self {X : Scheme.{u}} (L : X.Modules) {V : X.Opens} (h : V ≤ V)
    (a : L.val.obj (op V)) : (L.val.map (homOfLE h).op a : L.val.obj (op V)) = a :=
  ConcreteCategory.congr_hom (L.presheaf.map_id (op V)) a
private theorem mod_eqCov {X : Scheme.{u}} (M : X.Modules) {W : X.Opens} {ι : Type*}
    (V : ι → X.Opens) (hVW : ∀ i, V i ≤ W) (hcov : ⨆ i, V i = W) {a b : M.val.obj (op W)}
    (h : ∀ i, M.val.map (homOfLE (hVW i)).op a = M.val.map (homOfLE (hVW i)).op b) : a = b := by
  obtain ⟨_, _, hu⟩ := M.isSheaf.isSheafUniqueGluing V
    (fun i => M.presheaf.map (homOfLE (hVW i)).op a) fun _ _ => by
      change (M.presheaf.map _ ≫ M.presheaf.map _) a = (M.presheaf.map _ ≫ M.presheaf.map _) a
      rw [← M.presheaf.map_comp, ← M.presheaf.map_comp]; rfl
  have ha : M.presheaf.map (homOfLE (le_of_eq hcov)).op a =
      M.presheaf.map (homOfLE (le_of_eq hcov)).op b := by
    refine (hu _ fun i => ?_).trans (hu _ fun i => ?_).symm
    · change (M.presheaf.map _ ≫ M.presheaf.map _) a = _; rw [← M.presheaf.map_comp]; rfl
    · change (M.presheaf.map _ ≫ M.presheaf.map _) b = _
      rw [← M.presheaf.map_comp]; exact (h i).symm
  have hz (z : M.val.obj (op W)) : z = M.presheaf.map (homOfLE (le_of_eq hcov.symm)).op
      (M.presheaf.map (homOfLE (le_of_eq hcov)).op z) := by
    change z = (M.presheaf.map _ ≫ M.presheaf.map _) z; rw [← M.presheaf.map_comp]
    exact (mMap_self M le_rfl z).symm
  rw [hz a, hz b, ha]
private theorem mod_glue_of_cover {X : Scheme.{u}} (M : X.Modules) {W : X.Opens} {ι : Type*}
    (V : ι → X.Opens) (hVW : ∀ i, V i ≤ W) (hcov : ⨆ i, V i = W) (sf : ∀ i, M.val.obj (op (V i)))
    (hcompat : ∀ i j, M.val.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (sf i) =
      M.val.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (sf j)) :
    ∃ s : M.val.obj (op W), ∀ i, M.val.map (homOfLE (hVW i)).op s = sf i := by
  obtain ⟨s₀, hs₀, _⟩ := TopCat.Presheaf.IsSheaf.isSheafUniqueGluing M.isSheaf V sf fun i j =>
    hcompat i j
  refine ⟨M.presheaf.map (homOfLE (le_of_eq hcov.symm)).op s₀, fun i => ?_⟩
  change (M.presheaf.map _ ≫ M.presheaf.map _) s₀ = sf i; rw [← M.presheaf.map_comp]; exact hs₀ i
private theorem mod_isIso_bij {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) {ι : Type*}
    (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤)
    (hb : ∀ i W, W ≤ U i → Function.Bijective (φ.app W)) : IsIso φ := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]; intro W; rw [ConcreteCategory.isIso_iff_bijective]
  have na {A B : X.Opens} (h : B ≤ A) (z : M.val.obj (op A)) :=
    PresheafOfModules.naturality_apply φ.val (homOfLE h).op z
  refine ⟨fun a b h => mod_eqCov M (fun i => W ⊓ U i) (fun _ => inf_le_left) (xRes_infCov W U hU)
    fun i => (hb i (W ⊓ U i) inf_le_right).1 ((na (inf_le_left : W ⊓ U i ≤ W) a).trans
      ((congrArg (N.val.map (homOfLE inf_le_left).op) h).trans
        (na (inf_le_left : W ⊓ U i ≤ W) b).symm)), fun y => ?_⟩
  have hx (i : ι) := (hb i (W ⊓ U i) inf_le_right).2 (N.val.map (homOfLE inf_le_left).op y)
  have hxi (i : ι) : φ.val.app (op (W ⊓ U i)) (hx i).choose =
      N.val.map (homOfLE inf_le_left).op y := (hx i).choose_spec
  obtain ⟨x, hgx⟩ := mod_glue_of_cover M (fun i => W ⊓ U i) (fun _ => inf_le_left)
    (xRes_infCov W U hU) (fun i => (hx i).choose) fun i j =>
      (hb i ((W ⊓ U i) ⊓ (W ⊓ U j)) (inf_le_left.trans inf_le_right)).1 (by
        refine ((na (inf_le_left : (W ⊓ U i) ⊓ (W ⊓ U j) ≤ W ⊓ U i) _).trans ?_).trans
          (na (inf_le_right : (W ⊓ U i) ⊓ (W ⊓ U j) ≤ W ⊓ U j) _).symm
        rw [hxi i, hxi j]
        exact @Eq.trans (N.val.obj (op ((W ⊓ U i) ⊓ (W ⊓ U j)))) _ _ _
          (mMap_comp N inf_le_left inf_le_left y)
          (mMap_comp N inf_le_left inf_le_right y).symm)
  exact ⟨x, mod_eqCov N (fun i => W ⊓ U i) (fun _ => inf_le_left) (xRes_infCov W U hU) fun i =>
    (na (inf_le_left : W ⊓ U i ≤ W) x).symm.trans
      ((congrArg (φ.val.app (op (W ⊓ U i))) (hgx i)).trans (hxi i))⟩
private theorem imgPre {X : Scheme.{u}} {U W : X.Opens} (hW : W ≤ U) : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = W := by
  ext x; simp only [Scheme.Hom.image_preimage_eq_opensRange_inf, Opens.coe_inf, Set.mem_inter_iff,
    SetLike.mem_coe, and_iff_right_iff_imp]; exact fun hx => ⟨⟨x, hW hx⟩, rfl⟩
private theorem mod_isIso_res {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) {ι : Type*}
    (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤) (h : ∀ i, IsIso ((restrictFunctor (U i).ι).map φ)) :
    IsIso φ :=
  mod_isIso_bij φ U hU fun i W hW => by
    have _ := h i
    exact imgPre hW ▸ (show Function.Bijective (φ.app ((U i).ι ''ᵁ ((U i).ι ⁻¹ᵁ W))) from
      (ConcreteCategory.isIso_iff_bijective (((restrictFunctor (U i).ι).map φ).app
        ((U i).ι ⁻¹ᵁ W))).mp inferInstance)
private structure CocycleData (X : Scheme.{u}) (ι : Type u) where
  U : ι → X.Opens
  cover : ⨆ i, U i = ⊤
  g : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ
  diag : ∀ i : ι, g i i = 1
  cocycle : ∀ i j l : ι,
    xRes (inf_le_left : U i ⊓ U j ⊓ U l ≤ U i ⊓ U j) (g i j).val *
    xRes (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (g j l).val =
    xRes (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (g i l).val
private theorem CocycleData.mem_cov {X : Scheme.{u}} {ι : Type u} (C : CocycleData X ι) (x : X) :
    ∃ i, x ∈ C.U i := Opens.mem_iSup.mp (show x ∈ ⨆ i, C.U i from C.cover.symm ▸ trivial)
private theorem CocycleData.eq_inf {X : Scheme.{u}} {ι : Type u} (C : CocycleData X ι)
    {W : X.Opens} {a b : Γ(X, W)}
    (h : ∀ i, xRes (inf_le_left : W ⊓ C.U i ≤ W) a = xRes inf_le_left b) : a = b :=
  xRes_eq_of_cover _ (fun _ => inf_le_left) (xRes_infCov W C.U C.cover) h
private def CocycleData.GSec {X : Scheme.{u}} {ι : Type u} (C : CocycleData X ι)
    (s : ∀ i, Γ(X, C.U i)) : Prop :=
  ∀ i j, xRes inf_le_left (s i) = (C.g i j).val * xRes inf_le_right (s j)
private def CocycleData.GCov {X : Scheme.{u}} {ι : Type u} (C : CocycleData X ι) {m : ℕ}
    (s : Fin m → ∀ i, Γ(X, C.U i)) : Prop := ∀ i x, x ∈ C.U i → ∃ l, x ∈ X.basicOpen (s l i)
private theorem CocycleData.cocycle_le {X : Scheme.{u}} {ι : Type u} (C : CocycleData X ι)
    {W : X.Opens} {i j l : ι} (hi : W ≤ C.U i) (hj : W ≤ C.U j) (hl : W ≤ C.U l) :
    xRes (le_inf hi hj) (C.g i j).val * xRes (le_inf hj hl) (C.g j l).val =
      xRes (le_inf hi hl) (C.g i l).val := by
  simpa only [map_mul, xRes_comp] using congrArg (xRes (le_inf (le_inf hi hj) hl)) (C.cocycle i j l)
private def CocycleData.IsSec {X : Scheme.{u}} {ι : Type u} (C : CocycleData X ι) (W : X.Opens)
    (s : ∀ i, Γ(X, W ⊓ C.U i)) : Prop :=
  ∀ i j, xRes (inf_le_inf_left W inf_le_left : W ⊓ (C.U i ⊓ C.U j) ≤ W ⊓ C.U i) (s i) =
    xRes inf_le_right (C.g i j).val * xRes (inf_le_inf_left W inf_le_right) (s j)
private theorem CocycleData.isSec_le {X : Scheme.{u}} {ι : Type u} (C : CocycleData X ι)
    {W V : X.Opens} {s : ∀ i, Γ(X, W ⊓ C.U i)} (hs : C.IsSec W s) {i j : ι}
    (hW : V ≤ W) (hi : V ≤ C.U i) (hj : V ≤ C.U j) :
    xRes (le_inf hW hi) (s i) = xRes (le_inf hi hj) (C.g i j).val * xRes (le_inf hW hj) (s j) := by
  simpa only [map_mul, xRes_comp] using congrArg (xRes (le_inf hW (le_inf hi hj))) (hs i j)
private noncomputable def CocycleData.secSubgroup {X : Scheme.{u}} {ι : Type u}
    (C : CocycleData X ι) (W : X.Opens) : AddSubgroup (∀ i, Γ(X, W ⊓ C.U i)) where
  carrier := {s | C.IsSec W s}
  zero_mem' _ _ := by change xRes _ 0 = _ * xRes _ 0; simp
  add_mem' ha hb i j := by
    change xRes _ (_ + _) = _ * xRes _ (_ + _); rw [map_add, map_add, ha i j, hb i j, mul_add]
  neg_mem' ha i j := by
    change xRes _ (-_) = _ * xRes _ (-_); rw [map_neg, map_neg, ha i j, mul_neg]
private noncomputable instance CocycleData.secModule {X : Scheme.{u}} {ι : Type u}
    (C : CocycleData X ι) (W : X.Opens) : Module Γ(X, W) (C.secSubgroup W) where
  smul r s := ⟨fun i => xRes inf_le_left r * s.1 i, fun i j => by
    simp only [map_mul, xRes_comp, s.2 i j]; ring⟩
  one_smul s := sfext fun i => by change xRes _ 1 * s.1 i = s.1 i; simp
  mul_smul a b s := sfext fun i => by
    change xRes _ (a * b) * s.1 i = xRes _ a * (xRes _ b * s.1 i); rw [map_mul, mul_assoc]
  smul_zero _ := sfext fun _ => mul_zero _
  smul_add _ _ _ := sfext fun _ => mul_add _ _ _
  add_smul a b s := sfext fun i => by
    change xRes _ (a + b) * s.1 i = xRes _ a * s.1 i + xRes _ b * s.1 i; rw [map_add, add_mul]
  zero_smul _ := sfext fun _ => by change xRes _ 0 * _ = 0; rw [map_zero, zero_mul]
private noncomputable instance CocycleData.secModOp {X : Scheme.{u}} {ι : Type u}
    (C : CocycleData X ι)
    (W : X.Opensᵒᵖ) : Module (X.ringCatSheaf.obj.obj W) (C.secSubgroup W.unop) :=
  C.secModule W.unop
private noncomputable def CocycleData.presheaf {X : Scheme.{u}} {ι : Type u}
    (C : CocycleData X ι) : X.PresheafOfModules :=
  let _ := C.secModule
  let M : X.Opensᵒᵖ ⥤ AddCommGrpCat.{u} :=
    { obj := fun W => AddCommGrpCat.of (C.secSubgroup W.unop)
      map := fun {W V} f => AddCommGrpCat.ofHom
        { toFun := fun (s : C.secSubgroup W.unop) =>
            (⟨fun i => xRes (inf_le_inf_right _ (leOfHom f.unop)) (s.1 i), fun _ _ => by
              simpa only [xRes_comp] using C.isSec_le s.2 (inf_le_left.trans (leOfHom f.unop))
                (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)⟩ :
              C.secSubgroup V.unop)
          map_zero' := sfext fun _ => map_zero _
          map_add' := fun _ _ => sfext fun _ => map_add _ _ _ }
      map_id := fun _ => AddCommGrpCat.hom_ext
        (AddMonoidHom.ext fun s => sfext fun i => xRes_id (s.1 i))
      map_comp := fun _ _ => AddCommGrpCat.hom_ext
        (AddMonoidHom.ext fun s => sfext fun i => (xRes_comp _ _ (s.1 i)).symm) }
  let _ (W : X.Opensᵒᵖ) : Module (X.ringCatSheaf.obj.obj W) (M.obj W) := C.secModOp W
  PresheafOfModules.ofPresheaf M fun {W _} f r (s : C.secSubgroup W.unop) => sfext fun i =>
    let r' : Γ(X, W.unop) := r
    (map_mul (xRes _) (xRes _ r') (s.1 i)).trans
      (congrArg (· * xRes _ (s.1 i)) ((xRes_comp _ _ r').trans (xRes_comp _ _ r').symm))
private noncomputable def CocycleData.sheaf {X : Scheme.{u}} {ι : Type u}
    (C : CocycleData X ι) : X.Modules where
  val := C.presheaf
  isSheaf := by
    change TopCat.Presheaf.IsSheaf C.presheaf.presheaf
    rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]; intro α V sf hc
    have hci (Z : X.Opens) : (⨆ a, V a ⊓ Z) = (⨆ a, V a) ⊓ Z :=
      le_antisymm (iSup_le fun a => inf_le_inf_right _ (le_iSup V a)) fun _ hx =>
        let ⟨a, ha⟩ := Opens.mem_iSup.mp hx.1; Opens.mem_iSup.mpr ⟨a, ha, hx.2⟩
    have hgl (i : ι) := xRes_glue (fun a => V a ⊓ C.U i)
      (fun a => inf_le_inf_right _ (le_iSup V a)) (hci _) (fun a => (sf a).1 i) fun a b => by
        have hab : xRes (inf_le_inf_right _ inf_le_left) ((sf a).1 i) =
          xRes (inf_le_inf_right _ inf_le_right) ((sf b).1 i) :=
          congrFun (congrArg Subtype.val (hc a b)) i
        simpa only [xRes_comp] using congrArg (xRes (le_inf (inf_le_inf inf_le_left inf_le_left)
          (inf_le_left.trans inf_le_right))) hab
    have hs (i : ι) (a : α) := (hgl i).choose_spec.1 a
    exact ⟨(⟨fun i => (hgl i).choose, fun i j => xRes_eq_of_cover _
      (fun a => inf_le_inf_right _ (le_iSup V a)) (hci _) fun a => by
        have hk (l : ι) (hl : C.U i ⊓ C.U j ≤ C.U l) :
            xRes (le_inf (inf_le_left.trans (le_iSup V a)) (inf_le_right.trans hl) :
              V a ⊓ (C.U i ⊓ C.U j) ≤ _) (hgl l).choose =
            xRes (inf_le_inf_left (V a) hl) ((sf a).1 l) := by rw [← hs l a, xRes_comp]
        simp only [map_mul, xRes_comp]; rw [hk i inf_le_left, hk j inf_le_right]
        exact (sf a).2 i j⟩ : C.secSubgroup (⨆ a, V a)),
      fun a => sfext fun i => hs i a, fun _ h => sfext fun i => xRes_eq_of_cover _
        (fun a => inf_le_inf_right _ (le_iSup V a)) (hci _) fun a =>
          (congrFun (congrArg Subtype.val (h a)) i).trans (hs i a).symm⟩
private noncomputable def CocycleData.trivSec {X : Scheme.{u}} {ι : Type u} (C : CocycleData X ι)
    (i₀ : ι) {W : X.Opens} (hW : W ≤ C.U i₀) (r : Γ(X, W)) : C.secSubgroup W :=
  ⟨fun i => xRes (le_inf inf_le_right (inf_le_left.trans hW)) (C.g i i₀).val * xRes inf_le_left r,
    fun _ _ => by
      simp only [map_mul, xRes_comp, ← mul_assoc]; exact congrArg (· * _)
        (C.cocycle_le (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)
          (inf_le_left.trans hW)).symm⟩
private noncomputable def CocycleData.trivLinearEquiv {X : Scheme.{u}} {ι : Type u}
    (C : CocycleData X ι) (i₀ : ι) {W : X.Opens} (hW : W ≤ C.U i₀) :
    let _ := C.secModule W; C.secSubgroup W ≃ₗ[Γ(X, W)] Γ(X, W) :=
  let _ := C.secModule W
  { toFun := fun s => xRes (le_inf le_rfl hW) (s.1 i₀), map_add' := fun _ _ => map_add _ _ _
    map_smul' := fun r s => by
      change xRes _ (xRes _ r * s.1 i₀) = r * _; rw [map_mul, xRes_comp, xRes_id]
    invFun := fun r => C.trivSec i₀ hW r
    left_inv := fun s => sfext fun i => by
      dsimp only [trivSec]; simpa only [xRes_comp, xRes_id] using
        (C.isSec_le s.2 (inf_le_left : W ⊓ C.U i ≤ W) inf_le_right (inf_le_left.trans hW)).symm
    right_inv := fun r => by
      dsimp only [trivSec]; rw [map_mul, xRes_comp, xRes_comp, xRes_id, C.diag i₀]
      change xRes _ 1 * r = r; rw [map_one, one_mul] }
private noncomputable def CocycleData.resUnit {X : Scheme.{u}} {ι : Type u} (C : CocycleData X ι)
    (i₀ : ι) : (restrictFunctor (C.U i₀).ι).obj C.sheaf ≅
      SheafOfModules.unit (C.U i₀).toScheme.ringCatSheaf :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso (PresheafOfModules.isoMk
    (fun V => by
      let U₀ := C.U i₀; let W := U₀.ι ''ᵁ V.unop; let _ := C.secModule W
      let e₀ := C.trivLinearEquiv i₀ (U₀.ι_image_le V.unop)
      let eR : Γ(X, W) ≅ Γ(U₀.toScheme, V.unop) := U₀.ι.appIso V.unop
      let tS : ((restrictFunctor U₀.ι).obj C.sheaf).val.obj V → C.secSubgroup W := fun s => s
      let oS : C.secSubgroup W → ((restrictFunctor U₀.ι).obj C.sheaf).val.obj V := fun s => s
      exact ModuleCat.isoMk
        { hom := AddCommGrpCat.ofHom
            { toFun := fun s => eR.hom (e₀ (tS s))
              map_zero' := by change eR.hom (e₀ 0) = 0; rw [map_zero, map_zero]
              map_add' := fun a b => (congrArg eR.hom (e₀.map_add (tS a) (tS b))).trans
                (eR.hom.hom.map_add _ _) }
          inv := AddCommGrpCat.ofHom
            { toFun := fun (r : Γ(U₀.toScheme, V.unop)) => oS (e₀.symm (eR.inv r))
              map_zero' := by change oS (e₀.symm (eR.inv 0)) = 0; rw [map_zero, map_zero]; rfl
              map_add' := fun (a b : Γ(U₀.toScheme, V.unop)) => by
                change oS (e₀.symm (eR.inv (a + b))) = oS (e₀.symm _ + e₀.symm _)
                rw [map_add, map_add] }
          hom_inv_id := by
            ext s; change oS (e₀.symm (eR.inv (eR.hom (e₀ (tS s))))) = s
            rw [cr_hi eR, e₀.symm_apply_apply]
          inv_hom_id := by
            ext r; change eR.hom (e₀ (e₀.symm (eR.inv r))) = r
            rw [e₀.apply_symm_apply]; exact cr_ih eR r } fun r => by
        ext s; let r₀ : Γ(U₀.toScheme, V.unop) := r; let s₀ : C.secSubgroup W := tS s
        exact ((congrArg (· * eR.hom (e₀ s₀)) (cr_ih eR r₀).symm).trans
          (eR.hom.hom.map_mul _ _).symm).trans (congrArg eR.hom (e₀.map_smul _ s₀).symm))
    fun V₁ V₂ f => by
      let U₀ := C.U i₀; ext s; let s₀ : C.secSubgroup (U₀.ι ''ᵁ V₁.unop) := s
      change (U₀.ι.appIso V₂.unop).hom (xRes _ (xRes _ (s₀.1 i₀))) = _
      exact (congrArg (U₀.ι.appIso V₂.unop).hom ((xRes_comp _ _ (s₀.1 i₀)).trans
        (xRes_comp _ _ (s₀.1 i₀)).symm)).trans (ConcreteCategory.congr_hom
          (U₀.ι.appIso_hom_naturality f) (xRes (le_inf le_rfl (U₀.ι_image_le V₁.unop)) (s₀.1 i₀))))
private theorem CocycleData.isInvertibleSheaf {X : Scheme.{u}} {ι : Type u}
    (C : CocycleData X ι) : IsInvertibleSheaf C.sheaf := fun x =>
  let ⟨i, hi⟩ := C.mem_cov x; ⟨C.U i, hi, ⟨C.resUnit i⟩⟩
private noncomputable def CocycleData.unit (X : Scheme.{u}) (ι : Type u) (U : ι → X.Opens)
    (hU : ⨆ i, U i = ⊤) : CocycleData X ι where
  U := U; cover := hU; g _ _ := 1; diag _ := rfl
  cocycle _ _ _ := by change xRes _ 1 * xRes _ 1 = xRes _ 1; simp
private noncomputable def CocycleData.unitIso {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)
    (hU : ⨆ i, U i = ⊤) :
    (CocycleData.unit X ι U hU).sheaf ≅ SheafOfModules.unit X.ringCatSheaf := by
  let C := CocycleData.unit X ι U hU; let _ := C.secModOp
  let φ : SheafOfModules.unit X.ringCatSheaf ⟶ C.sheaf := ⟨{
    app := fun W => ModuleCat.ofHom (R := X.ringCatSheaf.obj.obj W)
      (X := X.ringCatSheaf.obj.obj W) (Y := C.secSubgroup W.unop)
      { toFun := fun r => ⟨fun _ => xRes inf_le_left (show Γ(X, W.unop) from r), fun _ _ => by
          change xRes _ (xRes _ _) = xRes _ 1 * xRes _ (xRes _ _)
          rw [map_one, one_mul, xRes_comp, xRes_comp]⟩
        map_add' := fun a b => sfext fun _ =>
          map_add _ (show Γ(X, W.unop) from a) (show Γ(X, W.unop) from b)
        map_smul' := fun r s => sfext fun _ =>
          map_mul _ (show Γ(X, W.unop) from r) (show Γ(X, W.unop) from s) }
    naturality := fun {W₁ _} f => ModuleCat.hom_ext (LinearMap.ext fun r => sfext fun _ => by
      let r₀ : Γ(X, W₁.unop) := r
      change xRes _ (xRes (leOfHom f.unop) r₀) = xRes _ (xRes _ r₀); rw [xRes_comp, xRes_comp]) }⟩
  have _ : IsIso φ := mod_isIso_bij φ U hU fun i W hW => ⟨fun a b hab => by
    have h := congrArg (xRes (le_inf le_rfl hW)) (congrFun (congrArg Subtype.val hab) i)
    exact ((xRes_comp _ (inf_le_left : W ⊓ U i ≤ W) a).trans (xRes_id a)).symm.trans
      (h.trans ((xRes_comp _ (inf_le_left : W ⊓ U i ≤ W) b).trans (xRes_id b))), fun s => by
    let s₀ : C.secSubgroup W := s
    refine ⟨xRes (le_inf le_rfl hW) (s₀.1 i), sfext fun j =>
      (xRes_comp (inf_le_left : W ⊓ U j ≤ W) _ (s₀.1 i)).trans ?_⟩
    have hs := C.isSec_le s₀.2 (inf_le_left : W ⊓ U j ≤ W) inf_le_right (inf_le_left.trans hW)
    rw [show (C.g j i).val = 1 from rfl, map_one, one_mul] at hs; exact hs.symm.trans (xRes_id _)⟩
  exact (asIso φ).symm
private theorem unit_can {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (u : Rˣ) (a : S) :
    a * f u.val * f u.inv = a := by rw [mul_assoc, ← map_mul, u.val_inv, map_one, mul_one]
private def CocycleData.Cob1 {X : Scheme.{u}} {ι₁ ι₂ : Type u} (C₁ : CocycleData X ι₁)
    (C₂ : CocycleData X ι₂) (u : ∀ i j, Γ(X, C₁.U i ⊓ C₂.U j)ˣ) : Prop :=
  ∀ i i' j, xRes (inf_le_left : C₁.U i ⊓ C₁.U i' ⊓ C₂.U j ≤ C₁.U i ⊓ C₁.U i') (C₁.g i i').val *
    xRes (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (u i' j).val =
    xRes (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (u i j).val
private def CocycleData.Cob2 {X : Scheme.{u}} {ι₁ ι₂ : Type u} (C₁ : CocycleData X ι₁)
    (C₂ : CocycleData X ι₂) (u : ∀ i j, Γ(X, C₁.U i ⊓ C₂.U j)ˣ) : Prop :=
  ∀ i j j', xRes (inf_le_left : C₁.U i ⊓ C₂.U j ⊓ C₂.U j' ≤ C₁.U i ⊓ C₂.U j) (u i j).val *
    xRes (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (C₂.g j j').val =
    xRes (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (u i j').val
private theorem CocycleData.cob1_inv {X : Scheme.{u}} {ι₁ ι₂ : Type u} {C₁ : CocycleData X ι₁}
    {C₂ : CocycleData X ι₂} {u : ∀ i j, Γ(X, C₁.U i ⊓ C₂.U j)ˣ} (h1 : C₁.Cob1 C₂ u) {V : X.Opens}
    {i i' : ι₁} {j : ι₂} (hi : V ≤ C₁.U i) (hi' : V ≤ C₁.U i') (hj : V ≤ C₂.U j) :
    xRes (le_inf hi hj) (u i j).inv * xRes (le_inf hi hi') (C₁.g i i').val =
      xRes (le_inf hi' hj) (u i' j).inv := by
  have hr := congrArg (xRes (le_inf (le_inf hi hi') hj)) (h1 i i' j)
  simp only [map_mul, xRes_comp] at hr
  rw [← unit_can (xRes (le_inf hi' hj)) (u i' j) (_ * _), mul_assoc (xRes _ (u i j).inv), hr,
    ← map_mul, (u i j).inv_val, map_one, one_mul]
private theorem CocycleData.cob2_inv {X : Scheme.{u}} {ι₁ ι₂ : Type u} {C₁ : CocycleData X ι₁}
    {C₂ : CocycleData X ι₂} {u : ∀ i j, Γ(X, C₁.U i ⊓ C₂.U j)ˣ} (h2 : C₁.Cob2 C₂ u) {V : X.Opens}
    {i : ι₁} {j j' : ι₂} (hi : V ≤ C₁.U i) (hj : V ≤ C₂.U j) (hj' : V ≤ C₂.U j') :
    xRes (le_inf hi hj) (u i j).inv =
      xRes (le_inf hj hj') (C₂.g j j').val * xRes (le_inf hi hj') (u i j').inv := by
  have hr := congrArg (xRes (le_inf (le_inf hi hj) hj')) (h2 i j j')
  simp only [map_mul, xRes_comp] at hr; symm
  have rr (a b c d : Γ(X, V)) : a * b * c * d = c * a * b * d := by ring
  rw [← unit_can (xRes (le_inf hi hj)) (u i j) (_ * _), rr, hr, ← map_mul, (u i j').val_inv,
    map_one, one_mul]
private theorem CocycleData.cobGlue {X : Scheme.{u}} {ι₁ ι₂ : Type u} (C₁ : CocycleData X ι₁)
    (C₂ : CocycleData X ι₂) (u : ∀ i j, Γ(X, C₁.U i ⊓ C₂.U j)ˣ) (h1 : C₁.Cob1 C₂ u)
    (W : X.Opens) (s : C₁.secSubgroup W) (j : ι₂) :
    ∃ t : Γ(X, W ⊓ C₂.U j), ∀ i : ι₁,
      xRes (inf_le_left : (W ⊓ C₂.U j) ⊓ C₁.U i ≤ W ⊓ C₂.U j) t =
        xRes (le_inf inf_le_right (inf_le_left.trans inf_le_right)) (u i j).inv *
        xRes (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (s.1 i) :=
  (xRes_glue _ (fun _ => inf_le_left) (xRes_infCov _ C₁.U C₁.cover) _ fun i i' => by
    simp only [map_mul, xRes_comp]
    rw [C₁.isSec_le s.2 (V := ((W ⊓ C₂.U j) ⊓ C₁.U i) ⊓ ((W ⊓ C₂.U j) ⊓ C₁.U i'))
      (inf_le_left.trans (inf_le_left.trans inf_le_left)) (inf_le_left.trans inf_le_right)
      (inf_le_right.trans inf_le_right), ← mul_assoc,
      cob1_inv h1 (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
        (inf_le_left.trans (inf_le_left.trans inf_le_right))]).exists
private noncomputable def CocycleData.cobHom {X : Scheme.{u}} {ι₁ ι₂ : Type u}
    (C₁ : CocycleData X ι₁) (C₂ : CocycleData X ι₂) (u : ∀ i j, Γ(X, C₁.U i ⊓ C₂.U j)ˣ)
    (h1 : C₁.Cob1 C₂ u) (h2 : C₁.Cob2 C₂ u) : C₁.sheaf ⟶ C₂.sheaf := by
  let _ := C₁.secModOp; let _ := C₂.secModOp
  let fn (W : X.Opens) (s : C₁.secSubgroup W) : C₂.secSubgroup W :=
    ⟨fun j => (C₁.cobGlue C₂ u h1 W s j).choose, fun j j' => C₁.eq_inf fun i => by
      have ek (l : ι₂) (hl : C₂.U j ⊓ C₂.U j' ≤ C₂.U l) := congrArg (xRes (le_inf
        (inf_le_left.trans (inf_le_inf_left W hl)) inf_le_right :
        (W ⊓ (C₂.U j ⊓ C₂.U j')) ⊓ C₁.U i ≤ _)) ((C₁.cobGlue C₂ u h1 W s l).choose_spec i)
      have e1 := ek j inf_le_left; have e2 := ek j' inf_le_right
      simp only [map_mul, xRes_comp] at e1 e2 ⊢
      rw [e1, e2, ← mul_assoc, ← cob2_inv h2 inf_le_right
        (inf_le_left.trans (inf_le_right.trans inf_le_left))
        (inf_le_left.trans (inf_le_right.trans inf_le_right))]⟩
  have hsp (W : X.Opens) (s : C₁.secSubgroup W) (j : ι₂) (i : ι₁) :
      xRes (inf_le_left : (W ⊓ C₂.U j) ⊓ C₁.U i ≤ W ⊓ C₂.U j) ((fn W s).1 j) =
        xRes (le_inf inf_le_right (inf_le_left.trans inf_le_right)) (u i j).inv *
        xRes (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (s.1 i) :=
    (C₁.cobGlue C₂ u h1 W s j).choose_spec i
  exact ⟨{
    app := fun W => ModuleCat.ofHom (R := X.ringCatSheaf.obj.obj W)
      (X := C₁.secSubgroup W.unop) (Y := C₂.secSubgroup W.unop)
      { toFun := fn W.unop
        map_add' := fun s₁ s₂ => sfext fun j => C₁.eq_inf fun i => by
          change xRes _ ((fn W.unop (s₁ + s₂)).1 j) =
            xRes _ ((fn W.unop s₁).1 j + (fn W.unop s₂).1 j)
          rw [hsp, map_add, hsp, hsp]; change _ * xRes _ (s₁.1 i + s₂.1 i) = _
          rw [map_add, mul_add]
        map_smul' := fun r s => sfext fun j => C₁.eq_inf fun i => by
          let r₀ : Γ(X, W.unop) := r
          change xRes _ ((fn W.unop (r • s)).1 j) = xRes _ (xRes _ r₀ * (fn W.unop s).1 j)
          rw [hsp, map_mul, hsp]; change _ * xRes _ (xRes _ r₀ * s.1 i) = _
          simp only [map_mul, xRes_comp]; ring }
    naturality := fun {W V} f => ModuleCat.hom_ext (LinearMap.ext fun s => sfext fun j =>
      C₁.eq_inf fun i => by
        let s₀ : C₁.secSubgroup W.unop := s
        refine (hsp V.unop (C₁.sheaf.val.map f s) j i).trans ?_
        change _ * xRes _ (xRes _ (s₀.1 i)) = xRes _ (xRes _ ((fn W.unop s₀).1 j))
        simpa only [map_mul, xRes_comp] using (congrArg (xRes (le_inf
          (inf_le_left.trans (inf_le_inf_right _ (leOfHom f.unop))) inf_le_right))
          (hsp W.unop s₀ j i)).symm) }⟩
private theorem CocycleData.cobComp {X : Scheme.{u}} {ι₁ ι₂ : Type u} (C₁ : CocycleData X ι₁)
    (C₂ : CocycleData X ι₂) (u : ∀ i j, Γ(X, C₁.U i ⊓ C₂.U j)ˣ) (h1 : C₁.Cob1 C₂ u)
    (h2 : C₁.Cob2 C₂ u) (v : ∀ j i, Γ(X, C₂.U j ⊓ C₁.U i)ˣ) (hv1 : C₂.Cob1 C₁ v)
    (hv2 : C₂.Cob2 C₁ v)
    (huv : ∀ i j, (v j i).inv = xRes (le_inf inf_le_right inf_le_left) (u i j).val) :
    C₁.cobHom C₂ u h1 h2 ≫ C₂.cobHom C₁ v hv1 hv2 = 𝟙 C₁.sheaf := by
  ext W s; let s1 : C₁.secSubgroup W := s
  let s2 : C₂.secSubgroup W := (C₁.cobHom C₂ u h1 h2).val.app (op W) s
  refine sfext fun i => C₂.eq_inf fun j => ?_
  have ha := (C₂.cobGlue C₁ v hv1 W s2 i).choose_spec j
  have hb := congrArg (xRes (le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
    (inf_le_left.trans inf_le_right) : (W ⊓ C₁.U i) ⊓ C₂.U j ≤ _))
    ((C₁.cobGlue C₂ u h1 W s1 j).choose_spec i)
  rw [huv i j, xRes_comp] at ha; simp only [map_mul, xRes_comp] at hb
  exact ha.trans ((congrArg (_ * ·) hb).trans (by
    rw [← mul_assoc, ← map_mul, (u i j).val_inv, map_one, one_mul]; rfl))
private noncomputable def CocycleData.cobIso {X : Scheme.{u}} {ι₁ ι₂ : Type u}
    (C₁ : CocycleData X ι₁) (C₂ : CocycleData X ι₂) (u : ∀ i j, Γ(X, C₁.U i ⊓ C₂.U j)ˣ)
    (h1 : C₁.Cob1 C₂ u) (h2 : C₁.Cob2 C₂ u) : C₁.sheaf ≅ C₂.sheaf :=
  let v (j : ι₂) (i : ι₁) : Γ(X, C₂.U j ⊓ C₁.U i)ˣ :=
    Units.map (xRes (le_inf inf_le_right inf_le_left)).toMonoidHom (u i j)⁻¹
  have hv1 : C₂.Cob1 C₁ v := fun j j' i => by
    change xRes _ (C₂.g j j').val * xRes _ (xRes _ (u i j').inv) = xRes _ (xRes _ (u i j).inv)
    rw [xRes_comp, xRes_comp]
    exact (cob2_inv h2 inf_le_right (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_right)).symm
  have hv2 : C₂.Cob2 C₁ v := fun j i i' => by
    change xRes _ (xRes _ (u i j).inv) * xRes _ (C₁.g i i').val = xRes _ (xRes _ (u i' j).inv)
    rw [xRes_comp, xRes_comp]
    exact cob1_inv h1 (inf_le_left.trans inf_le_right) inf_le_right (inf_le_left.trans inf_le_left)
  ⟨C₁.cobHom C₂ u h1 h2, C₂.cobHom C₁ v hv1 hv2, C₁.cobComp C₂ u h1 h2 v hv1 hv2 fun _ _ => rfl,
    C₂.cobComp C₁ v hv1 hv2 u h1 h2 fun j i => by
      change (u i j).inv = xRes _ (xRes _ (u i j).inv); rw [xRes_comp, xRes_id]⟩
private noncomputable def CocycleData.refineIso {X : Scheme.{u}} {ι₁ ι₂ : Type u}
    (C₁ : CocycleData X ι₁) (C₂ : CocycleData X ι₂) (τ : ι₁ → ι₂) (hU : ∀ i, C₁.U i ≤ C₂.U (τ i))
    (hg : ∀ i i', (C₁.g i i').val = xRes (inf_le_inf (hU i) (hU i')) (C₂.g (τ i) (τ i')).val) :
    C₁.sheaf ≅ C₂.sheaf :=
  C₁.cobIso C₂ (fun i j => Units.map (xRes (inf_le_inf_right _ (hU i))).toMonoidHom (C₂.g (τ i) j))
    (fun i i' _ => by
      change xRes _ (C₁.g i i').val * xRes _ (xRes _ _) = xRes _ (xRes _ _)
      rw [hg i i', xRes_comp, xRes_comp, xRes_comp]
      exact C₂.cocycle_le ((inf_le_left.trans inf_le_left).trans (hU i))
        ((inf_le_left.trans inf_le_right).trans (hU i')) inf_le_right)
    fun i _ _ => by
      change xRes _ (xRes _ _) * xRes _ _ = xRes _ (xRes _ _); rw [xRes_comp, xRes_comp]
      exact C₂.cocycle_le ((inf_le_left.trans inf_le_left).trans (hU i))
        (inf_le_left.trans inf_le_right) inf_le_right
private theorem exists_cocycleData_of_isInvertibleSheaf {X : Scheme.{u}} {L : X.Modules}
    (hL : IsInvertibleSheaf L) : ∃ C : CocycleData X X, Nonempty (L ≅ C.sheaf) := by
  let U (i : X) : X.Opens := (hL i).choose
  have hxU (i : X) : i ∈ U i := (hL i).choose_spec.1
  have hcov : (⨆ i, U i) = ⊤ := top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ⟨x, hxU x⟩
  let e (i : X) : (restrictFunctor (U i).ι).obj L ≅
    SheafOfModules.unit (U i).toScheme.ringCatSheaf := Classical.choice (hL i).choose_spec.2
  clear_value U e
  let tR (i : X) {W : X.Opens} (hW : W ≤ U i) (m : L.val.obj (op W)) : Γ(X, W) :=
    xRes (le_of_eq (imgPre hW).symm) (((U i).ι.appIso ((U i).ι ⁻¹ᵁ W)).inv
      (((e i).hom.val.app (op ((U i).ι ⁻¹ᵁ W))) (L.val.map (homOfLE (le_of_eq (imgPre hW))).op m)))
  let fR (i : X) {W : X.Opens} (hW : W ≤ U i) (r : Γ(X, W)) : L.val.obj (op W) :=
    L.val.map (homOfLE (le_of_eq (imgPre hW).symm)).op (((e i).inv.val.app (op ((U i).ι ⁻¹ᵁ W)))
      (((U i).ι.appIso ((U i).ι ⁻¹ᵁ W)).hom (xRes (le_of_eq (imgPre hW)) r)))
  have htA (i : X) {W : X.Opens} (hW : W ≤ U i) (a b : L.val.obj (op W)) :
      tR i hW (a + b) = tR i hW a + tR i hW b := by
    let V := (U i).ι ⁻¹ᵁ W; let fL := (L.val.map (homOfLE (le_of_eq (imgPre hW))).op).hom
    let fE := ((e i).hom.val.app (op V)).hom; let fI := ((U i).ι.appIso V).inv.hom
    exact (congrArg (xRes (le_of_eq (imgPre hW).symm))
      ((congrArg fI ((congrArg fE (fL.map_add a b)).trans (fE.map_add _ _))).trans
        (fI.map_add _ _))).trans (map_add _ _ _)
  have htS (i : X) {W : X.Opens} (hW : W ≤ U i) (r : X.ringCatSheaf.obj.obj (op W))
      (a : L.val.obj (op W)) : tR i hW (r • a) = (show Γ(X, W) from r) * tR i hW a := by
    let V := (U i).ι ⁻¹ᵁ W; have hi := imgPre hW; let r₀ : Γ(X, W) := r
    let eA := (U i).ι.appIso V; let rV0 : Γ((U i).toScheme, V) := eA.hom (xRes (le_of_eq hi) r₀)
    let rV : (U i).toScheme.ringCatSheaf.obj.obj (op V) := rV0
    have hrV : eA.inv rV0 = xRes (le_of_eq hi) r₀ := cr_hi eA _
    let a' : L.val.obj (op ((U i).ι ''ᵁ V)) := L.val.map (homOfLE (le_of_eq hi)).op a
    let aV : ((restrictFunctor (U i).ι).obj L).val.obj (op V) := a'
    have hm : (L.val.map (homOfLE (le_of_eq hi)).op (r • a) : L.val.obj (op ((U i).ι ''ᵁ V))) =
        (rV • aV : L.val.obj (op ((U i).ι ''ᵁ V))) :=
      (L.val.map_smul (homOfLE (le_of_eq hi)).op r a).trans (congrArg (· • a')
        (show X.ringCatSheaf.obj.map (homOfLE (le_of_eq hi)).op r =
          (eA.inv rV0 : X.ringCatSheaf.obj.obj _) from hrV.symm))
    have hl : (show Γ((U i).toScheme, V) from ((e i).hom.val.app (op V)) (rV • aV)) =
      rV0 * (show Γ((U i).toScheme, V) from ((e i).hom.val.app (op V)) aV) :=
      ((e i).hom.val.app (op V)).hom.map_smul rV aV
    dsimp only [tR]; exact (congrArg (fun z => xRes (le_of_eq hi.symm)
      (eA.inv (((e i).hom.val.app (op V)) z))) hm).trans
      (by rw [hl, map_mul, map_mul, hrV, xRes_comp, xRes_id] :
        xRes (le_of_eq hi.symm) (eA.inv (show Γ((U i).toScheme, V) from
          ((e i).hom.val.app (op V)) (rV • aV))) = r₀ * tR i hW a)
  have hL' (i : X) {W : X.Opens} (hW : W ≤ U i) (a : L.val.obj (op W)) :
      fR i hW (tR i hW a) = a := by
    let V := (U i).ι ⁻¹ᵁ W; dsimp only [fR, tR]
    set x₀ := ((e i).hom.val.app (op V)) (L.val.map (homOfLE (le_of_eq (imgPre hW))).op a)
    have h1 : ((U i).ι.appIso V).hom (xRes (le_of_eq (imgPre hW))
        (xRes (le_of_eq (imgPre hW).symm) (((U i).ι.appIso V).inv x₀))) = x₀ := by
      rw [xRes_comp, xRes_id]; exact cr_ih ((U i).ι.appIso V) x₀
    have h2 : ((e i).inv.val.app (op V)) x₀ = L.val.map (homOfLE (le_of_eq (imgPre hW))).op a := by
      change (((e i).hom ≫ (e i).inv).val.app _) _ = _; rw [(e i).hom_inv_id]; rfl
    exact (congrArg (L.val.map (homOfLE (le_of_eq (imgPre hW).symm)).op)
      ((congrArg ((e i).inv.val.app (op V)) h1).trans h2)).trans
      ((mMap_comp L (le_of_eq (imgPre hW)) (le_of_eq (imgPre hW).symm) a).trans
        (mMap_self L le_rfl a))
  have hR' (i : X) {W : X.Opens} (hW : W ≤ U i) (r : Γ(X, W)) : tR i hW (fR i hW r) = r := by
    let V := (U i).ι ⁻¹ᵁ W; dsimp only [fR, tR]
    set y₀ := ((e i).inv.val.app (op V)) (((U i).ι.appIso V).hom (xRes (le_of_eq (imgPre hW)) r))
    have h2 : ((e i).hom.val.app (op V)) y₀ =
        ((U i).ι.appIso V).hom (xRes (le_of_eq (imgPre hW)) r) := by
      change (((e i).inv ≫ (e i).hom).val.app _) _ = _; rw [(e i).inv_hom_id]; rfl
    change xRes _ (((U i).ι.appIso V).inv (((e i).hom.val.app (op V))
      (L.val.map (homOfLE (le_of_eq (imgPre hW))).op
        (L.val.map (homOfLE (le_of_eq (imgPre hW).symm)).op y₀ : L.val.obj (op W)) :
        L.val.obj (op ((U i).ι ''ᵁ V))))) = r
    rw [(mMap_comp L (le_of_eq (imgPre hW).symm) (le_of_eq (imgPre hW)) y₀).trans
      (mMap_self L le_rfl y₀), h2, cr_hi ((U i).ι.appIso V),
      xRes_comp, xRes_id]
  have hfS (i : X) {W : X.Opens} (hW : W ≤ U i) (r : X.ringCatSheaf.obj.obj (op W)) (s : Γ(X, W)) :
      fR i hW ((show Γ(X, W) from r) * s) = r • fR i hW s := by
    have ht := htS i hW r (fR i hW s); rw [hR' i hW] at ht; rw [← ht, hL' i hW]
  have htE (i : X) {W₁ W₂ : X.Opens} (h₁ : W₁ ≤ U i) (h₂ : W₂ ≤ W₁) (a : L.val.obj (op W₁)) :
      xRes h₂ (tR i h₁ a) = tR i (h₂.trans h₁) (L.val.map (homOfLE h₂).op a) := by
    have hfV : (U i).ι ⁻¹ᵁ W₂ ≤ (U i).ι ⁻¹ᵁ W₁ := fun _ hx => h₂ hx
    have hle := Scheme.Hom.image_mono (U i).ι hfV
    dsimp only [tR]; rw [xRes_comp, show xRes (h₂.trans (le_of_eq (imgPre h₁).symm)) =
      xRes ((le_of_eq (imgPre (h₂.trans h₁)).symm).trans hle) from rfl,
      ← xRes_comp (le_of_eq (imgPre (h₂.trans h₁)).symm) hle]; congr 1
    have hn := (PresheafOfModules.naturality_apply (e i).hom.val (homOfLE hfV).op
      (L.val.map (homOfLE (le_of_eq (imgPre h₁))).op a)).symm.trans
      (congrArg ((e i).hom.val.app (op ((U i).ι ⁻¹ᵁ W₂))).hom
        ((mMap_comp L (le_of_eq (imgPre h₁)) hle a).trans
          (mMap_comp L h₂ (le_of_eq (imgPre (h₂.trans h₁))) a).symm))
    exact (ConcreteCategory.congr_hom
      ((U i).ι.appIso_inv_naturality (homOfLE hfV).op).symm _).trans
      (congrArg ((U i).ι.appIso ((U i).ι ⁻¹ᵁ W₂)).inv.hom hn)
  have hfE (i : X) {W₁ W₂ : X.Opens} (h₁ : W₁ ≤ U i) (h₂ : W₂ ≤ W₁) (r : Γ(X, W₁)) :
      (L.val.map (homOfLE h₂).op (fR i h₁ r) : L.val.obj (op W₂)) =
        fR i (h₂.trans h₁) (xRes h₂ r) := by
    have ht := htE i h₁ h₂ (fR i h₁ r); rw [hR' i h₁] at ht
    exact (hL' i (h₂.trans h₁) _).symm.trans (congrArg (fR i (h₂.trans h₁)) ht.symm)
  clear_value tR fR
  have hTr (i j : X) {W : X.Opens} (hi : W ≤ U i) (hj : W ≤ U j) (a : L.val.obj (op W)) :
      tR i hi a = tR i hi (fR j hj 1) * tR j hj a := by
    let rj : X.ringCatSheaf.obj.obj (op W) := tR j hj a
    conv_lhs => rw [show a = rj • fR j hj 1 by rw [← hfS j hj rj 1, mul_one, hL' j hj]]
    rw [htS i hi rj, mul_comm]
  let gv (i j : X) : Γ(X, U i ⊓ U j) := tR i inf_le_left (fR j inf_le_right 1)
  have hgR (i j : X) {W : X.Opens} (hi : W ≤ U i) (hj : W ≤ U j) :
      xRes (le_inf hi hj) (gv i j) = tR i hi (fR j hj 1) := by
    dsimp only [gv]; rw [htE i inf_le_left (le_inf hi hj), hfE j inf_le_right (le_inf hi hj),
      map_one]
  have hgM (i j l : X) {W : X.Opens} (hi : W ≤ U i) (hj : W ≤ U j) (hl : W ≤ U l) :
      xRes (le_inf hi hj) (gv i j) * xRes (le_inf hj hl) (gv j l) = xRes (le_inf hi hl) (gv i l) :=
    by rw [hgR i j hi hj, hgR j l hj hl, hgR i l hi hl]; exact (hTr i j hi hj (fR l hl 1)).symm
  have hgD (i : X) : gv i i = 1 := hR' i inf_le_left 1
  clear_value gv
  let C : CocycleData X X :=
    { U := U, cover := hcov, diag := fun i => Units.ext (hgD i)
      g := fun i j => ⟨gv i j, xRes (le_inf inf_le_right inf_le_left) (gv j i),
        by simpa only [xRes_id, hgD i, map_one] using
          hgM i j i (inf_le_left : U i ⊓ U j ≤ U i) inf_le_right inf_le_left,
        by simpa only [xRes_id, hgD j, map_one] using
          hgM j i j (inf_le_right : U i ⊓ U j ≤ U j) inf_le_left inf_le_right⟩
      cocycle := fun i j l => hgM i j l (inf_le_left.trans inf_le_left)
        (inf_le_left.trans inf_le_right) inf_le_right }
  let φ : L ⟶ C.sheaf := ⟨{
    app := fun W => ModuleCat.ofHom (R := X.ringCatSheaf.obj.obj W) (X := L.val.obj W)
      (Y := C.secSubgroup W.unop)
      { toFun := fun a => ⟨fun i => tR i inf_le_right (L.val.map (homOfLE inf_le_left).op a),
          fun i j => by
            have hk (l : X) (hl : U i ⊓ U j ≤ U l) : xRes (inf_le_inf_left W.unop hl)
                (tR l inf_le_right (L.val.map (homOfLE inf_le_left).op a)) =
                tR l (inf_le_right.trans hl) (L.val.map (homOfLE inf_le_left).op a) :=
              (htE l (inf_le_right : W.unop ⊓ U l ≤ U l) _ _).trans
                (congrArg (tR l (inf_le_right.trans hl))
                  (mMap_comp L (inf_le_left : W.unop ⊓ U l ≤ W.unop) (inf_le_inf_left W.unop hl) a))
            exact (hk i inf_le_left).trans ((hTr i j (inf_le_right.trans inf_le_left)
              (inf_le_right.trans inf_le_right) _).trans (congrArg₂ (· * ·)
                (hgR i j (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)).symm
                (hk j inf_le_right).symm))⟩
        map_add' := fun a b => sfext fun i => by
          let mp := L.val.map (homOfLE (inf_le_left : W.unop ⊓ U i ≤ W.unop)).op
          exact (congrArg (tR i inf_le_right) (show (mp (a + b) : L.val.obj (op (W.unop ⊓ U i))) =
            (mp a : L.val.obj (op (W.unop ⊓ U i))) + mp b from mp.hom.map_add a b)).trans
            (htA i inf_le_right _ _)
        map_smul' := fun r a => sfext fun i => (congrArg (tR i inf_le_right)
          (L.val.map_smul (homOfLE (inf_le_left : W.unop ⊓ U i ≤ W.unop)).op r a)).trans
          (htS i _ _ _) }
    naturality := fun {W₁ W₂} f => ModuleCat.hom_ext (LinearMap.ext fun a => sfext fun i => by
      let a₂ : L.val.obj W₂ := L.val.map f a
      change tR i inf_le_right (L.val.map (homOfLE inf_le_left).op a₂) = _
      exact (congrArg (tR i inf_le_right) ((mMap_comp L (leOfHom f.unop)
        (inf_le_left : W₂.unop ⊓ U i ≤ W₂.unop) a).trans (mMap_comp L
          (inf_le_left : W₁.unop ⊓ U i ≤ W₁.unop) (inf_le_inf_right (U i) (leOfHom f.unop)) a
          ).symm)).trans (htE i (inf_le_right : W₁.unop ⊓ U i ≤ U i) _ _).symm) }⟩
  have hφ (W : X.Opens) (a : L.val.obj (op W)) (i : X) :
      (show C.secSubgroup W from φ.val.app (op W) a).1 i =
        tR i inf_le_right (L.val.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op a) := rfl
  clear_value φ
  refine ⟨C, ⟨@asIso _ _ _ _ φ (mod_isIso_bij φ U hcov fun i W hW =>
    ⟨fun a b hab => ?_, fun s => ?_⟩)⟩⟩
  · have hz (z : L.val.obj (op W)) : xRes (le_inf le_rfl hW) (tR i inf_le_right
        (L.val.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op z)) = tR i hW z :=
      (htE i (inf_le_right : W ⊓ U i ≤ U i) (le_inf le_rfl hW) _).trans (congrArg (tR i hW)
        ((mMap_comp L (inf_le_left : W ⊓ U i ≤ W) _ z).trans (mMap_self L le_rfl z)))
    exact (hL' i hW a).symm.trans ((congrArg (fR i hW) ((hz a).symm.trans ((congrArg _
      ((hφ W a i).symm.trans ((congrFun (congrArg Subtype.val hab) i).trans (hφ W b i)))).trans
      (hz b)))).trans (hL' i hW b))
  · let s₀ : C.secSubgroup W := s
    refine ⟨fR i hW (xRes (le_inf le_rfl hW) (s₀.1 i)), sfext fun j => (hφ W _ j).trans ?_⟩
    rw [hfE i hW (inf_le_left : W ⊓ U j ≤ W), xRes_comp]
    let r₀ : X.ringCatSheaf.obj.obj (op (W ⊓ U j)) :=
      xRes (le_inf (inf_le_left : W ⊓ U j ≤ W) (inf_le_left.trans hW)) (s₀.1 i)
    rw [show fR i (inf_le_left.trans hW : W ⊓ U j ≤ U i) r₀ = r₀ • fR i (inf_le_left.trans hW) 1
      by rw [← hfS i _ r₀ 1, mul_one], htS j inf_le_right,
      ← hgR j i inf_le_right (inf_le_left.trans hW), mul_comm]
    have hs := C.isSec_le s₀.2 (inf_le_left : W ⊓ U j ≤ W) inf_le_right (inf_le_left.trans hW)
    rw [xRes_id] at hs; exact hs.symm
end S1

section S1b
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
private noncomputable def sheafifyIso {X : Scheme.{u}} (P : X.PresheafOfModules) (Q : X.Modules)
    (φ₀ : P ⟶ Q.val) {ι : Type*} (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤)
    (hb : ∀ i W, W ≤ U i → Function.Bijective (φ₀.app (op W))) :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj P ≅ Q := by
  let J := Opens.grothendieckTopology X; let ψ₀ := (PresheafOfModules.toPresheaf _).map φ₀
  have hli₀ : Presheaf.IsLocallyInjective J ψ₀ := ⟨fun {W} a b h x hx =>
    let ⟨i, hi⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ i, U i from hU.symm ▸ trivial)
    ⟨W.unop ⊓ U i, homOfLE inf_le_left, (hb i _ inf_le_right).1
      ((PresheafOfModules.naturality_apply φ₀ (homOfLE (inf_le_left : W.unop ⊓ U i ≤ _)).op a).trans
        ((congrArg (Q.val.map (homOfLE inf_le_left).op) h).trans
          (PresheafOfModules.naturality_apply φ₀
            (homOfLE (inf_le_left : W.unop ⊓ U i ≤ _)).op b).symm)), hx, hi⟩⟩
  have hls₀ : Presheaf.IsLocallySurjective J ψ₀ := ⟨fun {W} s x hx =>
    let ⟨i, hi⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ i, U i from hU.symm ▸ trivial)
    ⟨W ⊓ U i, homOfLE inf_le_left, (hb i _ inf_le_right).2 (Q.val.map (homOfLE inf_le_left).op s),
      hx, hi⟩⟩
  let φ :=
    ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv P Q).symm φ₀
  let tS := toSheafify J P.presheaf; let fS := (SheafOfModules.toSheaf X.ringCatSheaf).map φ
  have hf : tS ≫ fS.hom = ψ₀ := congrArg ((PresheafOfModules.toPresheaf _).map)
    (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv P Q
      ).apply_symm_apply φ₀)
  have _ : Presheaf.IsLocallySurjective J (tS ≫ fS.hom) := hf.symm ▸ hls₀
  have _ : IsIso fS := (Sheaf.isLocallyBijective_iff_isIso _).mp
    ⟨⟨((Presheaf.comp_isLocallyInjective_iff J tS fS.hom).mp (hf.symm ▸ hli₀)).equalizerSieve_mem⟩,
     ⟨(Presheaf.isLocallySurjective_of_isLocallySurjective J tS fS.hom).imageSieve_mem⟩⟩
  have _ : IsIso φ := isIso_of_reflects_iso φ (SheafOfModules.toSheaf X.ringCatSheaf)
  exact asIso φ
private noncomputable def tensorSheafCongr {X : Scheme.{u}} {L₁ L₂ M₁ M₂ : X.Modules}
    (eL : L₁ ≅ L₂) (eM : M₁ ≅ M₂) : tensorSheaf L₁ M₁ ≅ tensorSheaf L₂ M₂ :=
  have h {A B D E : X.Modules} {a : A ⟶ B} {b : B ⟶ A} {c : D ⟶ E} {d : E ⟶ D}
      (h1 : a ≫ b = 𝟙 A) (h2 : c ≫ d = 𝟙 D) :
        PresheafOfModulesOfCommRing.Monoidal.tensorHom a.val c.val ≫
        PresheafOfModulesOfCommRing.Monoidal.tensorHom b.val d.val = 𝟙 _ := by
    ext1 W; exact ModuleCat.MonoidalCategory.tensor_ext fun x y => congrArg₂ (TensorProduct.tmul _)
      (ConcreteCategory.congr_hom (congrArg (fun g => g.val.app W) h1) x)
      (ConcreteCategory.congr_hom (congrArg (fun g => g.val.app W) h2) y)
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
    ⟨_, _, h eL.hom_inv_id eM.hom_inv_id, h eL.inv_hom_id eM.inv_hom_id⟩
private noncomputable def tensorPowerCongr {X : Scheme.{u}} {L₁ L₂ : X.Modules} (e : L₁ ≅ L₂) :
    ∀ m : ℕ, tensorPower L₁ m ≅ tensorPower L₂ m
  | 0 => Iso.refl _
  | m + 1 => tensorSheafCongr (tensorPowerCongr e m) e
private noncomputable def CocycleData.mul {X : Scheme.{u}} {ι₁ ι₂ : Type u}
    (C₁ : CocycleData X ι₁) (C₂ : CocycleData X ι₂) : CocycleData X (ι₁ × ι₂) where
  U p := C₁.U p.1 ⊓ C₂.U p.2
  cover := top_le_iff.mp fun x _ =>
    let ⟨i, hi⟩ := C₁.mem_cov x; let ⟨j, hj⟩ := C₂.mem_cov x; Opens.mem_iSup.mpr ⟨(i, j), hi, hj⟩
  g p q := Units.map (xRes (inf_le_inf inf_le_left inf_le_left)).toMonoidHom (C₁.g p.1 q.1) *
    Units.map (xRes (inf_le_inf inf_le_right inf_le_right)).toMonoidHom (C₂.g p.2 q.2)
  diag p := Units.ext (by
    change xRes _ (C₁.g p.1 p.1).val * xRes _ (C₂.g p.2 p.2).val = 1
    rw [C₁.diag, C₂.diag]; change xRes _ 1 * xRes _ 1 = 1; simp)
  cocycle p q r := by
    change xRes _ (xRes _ _ * xRes _ _) * xRes _ (xRes _ _ * xRes _ _) =
      xRes _ (xRes _ _ * xRes _ _)
    simp only [map_mul, xRes_comp]
    let W := (C₁.U p.1 ⊓ C₂.U p.2) ⊓ (C₁.U q.1 ⊓ C₂.U q.2) ⊓ (C₁.U r.1 ⊓ C₂.U r.2)
    rw [← C₁.cocycle_le (W := W) ((inf_le_left.trans inf_le_left).trans inf_le_left)
        ((inf_le_left.trans inf_le_right).trans inf_le_left) (inf_le_right.trans inf_le_left),
      ← C₂.cocycle_le (W := W) ((inf_le_left.trans inf_le_left).trans inf_le_right)
        ((inf_le_left.trans inf_le_right).trans inf_le_right) (inf_le_right.trans inf_le_right)]
    ring
private noncomputable def CocycleData.pow {X : Scheme.{u}} {ι : Type u} (C : CocycleData X ι)
    (m : ℕ) : CocycleData X ι where
  U := C.U; cover := C.cover; g i j := C.g i j ^ m; diag i := by rw [C.diag i, one_pow]
  cocycle i j l := by
    change xRes _ (_ ^ m) * xRes _ (_ ^ m) = xRes _ (_ ^ m)
    rw [map_pow, map_pow, map_pow, ← mul_pow, C.cocycle]
private noncomputable def CocycleData.tensorIso {X : Scheme.{u}} {ι₁ ι₂ : Type u}
    (C₁ : CocycleData X ι₁) (C₂ : CocycleData X ι₂) :
    tensorSheaf C₁.sheaf C₂.sheaf ≅ (C₁.mul C₂).sheaf := by
  let bil (W : X.Opens) (s₁ : C₁.secSubgroup W) (s₂ : C₂.secSubgroup W) :
      (C₁.mul C₂).secSubgroup W :=
    ⟨fun p => xRes (inf_le_inf_left W inf_le_left) (s₁.1 p.1) *
        xRes (inf_le_inf_left W inf_le_right) (s₂.1 p.2), fun p q => by
      let V : X.Opens := W ⊓ ((C₁.U p.1 ⊓ C₂.U p.2) ⊓ (C₁.U q.1 ⊓ C₂.U q.2))
      change xRes (inf_le_inf_left W inf_le_left : V ≤ _)
          (xRes (inf_le_inf_left W inf_le_left) (s₁.1 p.1) *
            xRes (inf_le_inf_left W inf_le_right) (s₂.1 p.2)) =
        xRes (inf_le_right : V ≤ _) (xRes (inf_le_inf inf_le_left inf_le_left) (C₁.g p.1 q.1).val *
          xRes (inf_le_inf inf_le_right inf_le_right) (C₂.g p.2 q.2).val) *
        xRes (inf_le_inf_left W inf_le_right : V ≤ _)
          (xRes (inf_le_inf_left W inf_le_left) (s₁.1 q.1) *
            xRes (inf_le_inf_left W inf_le_right) (s₂.1 q.2))
      simp only [map_mul, xRes_comp]
      rw [C₁.isSec_le (V := V) s₁.2 inf_le_left
          (inf_le_right.trans (inf_le_left.trans inf_le_left))
          (inf_le_right.trans (inf_le_right.trans inf_le_left)),
        C₂.isSec_le (V := V) s₂.2 inf_le_left
          (inf_le_right.trans (inf_le_left.trans inf_le_right))
          (inf_le_right.trans (inf_le_right.trans inf_le_right))]; ring⟩
  let φ₀ : PresheafOfModulesOfCommRing.Monoidal.tensorObj C₁.sheaf.val C₂.sheaf.val ⟶
      (C₁.mul C₂).sheaf.val :=
    { app := fun W => ModuleCat.MonoidalCategory.tensorLift
        (fun s₁ s₂ => show (C₁.mul C₂).sheaf.val.obj W from
          bil W.unop (show C₁.secSubgroup W.unop from s₁) (show C₂.secSubgroup W.unop from s₂))
        (fun s₁ s₁' s₂ => sfext fun p => by
          let a : C₁.secSubgroup W.unop := s₁; let a' : C₁.secSubgroup W.unop := s₁'
          let b : C₂.secSubgroup W.unop := s₂
          change (xRes _ (a.1 p.1 + a'.1 p.1) * xRes _ (b.1 p.2) :
            Γ(X, W.unop ⊓ (C₁.U p.1 ⊓ C₂.U p.2))) =
            xRes _ (a.1 p.1) * xRes _ (b.1 p.2) + xRes _ (a'.1 p.1) * xRes _ (b.1 p.2)
          rw [map_add, add_mul])
        (fun r s₁ s₂ => sfext fun p => by
          let r₀ : Γ(X, W.unop) := r; let a : C₁.secSubgroup W.unop := s₁
          let b : C₂.secSubgroup W.unop := s₂
          change (xRes _ (xRes _ r₀ * a.1 p.1) * xRes _ (b.1 p.2) :
            Γ(X, W.unop ⊓ (C₁.U p.1 ⊓ C₂.U p.2))) =
            xRes _ r₀ * (xRes _ (a.1 p.1) * xRes _ (b.1 p.2))
          rw [map_mul, xRes_comp, mul_assoc]; rfl)
        (fun s₁ s₂ s₂' => sfext fun p => by
          let b : C₁.secSubgroup W.unop := s₁
          let a : C₂.secSubgroup W.unop := s₂; let a' : C₂.secSubgroup W.unop := s₂'
          change (xRes _ (b.1 p.1) * xRes _ (a.1 p.2 + a'.1 p.2) :
            Γ(X, W.unop ⊓ (C₁.U p.1 ⊓ C₂.U p.2))) =
            xRes _ (b.1 p.1) * xRes _ (a.1 p.2) + xRes _ (b.1 p.1) * xRes _ (a'.1 p.2)
          rw [map_add, mul_add])
        (fun r s₁ s₂ => sfext fun p => by
          let r₀ : Γ(X, W.unop) := r; let b : C₁.secSubgroup W.unop := s₁
          let a : C₂.secSubgroup W.unop := s₂
          change (xRes _ (b.1 p.1) * xRes _ (xRes _ r₀ * a.1 p.2) :
            Γ(X, W.unop ⊓ (C₁.U p.1 ⊓ C₂.U p.2))) =
            xRes _ r₀ * (xRes _ (b.1 p.1) * xRes _ (a.1 p.2))
          rw [map_mul, xRes_comp, mul_left_comm]; rfl)
      naturality := fun {W V} g => ModuleCat.MonoidalCategory.tensor_ext fun s₁ s₂ => sfext fun p =>
        by
          let a₁ : C₁.secSubgroup W.unop := s₁; let a₂ : C₂.secSubgroup W.unop := s₂
          have h1 := xRes_comp (inf_le_inf_left V.unop (inf_le_left : C₁.U p.1 ⊓ C₂.U p.2 ≤ _))
            (inf_le_inf_right (C₁.U p.1) (leOfHom g.unop)) (a₁.1 p.1)
          have h2 := xRes_comp (inf_le_inf_left V.unop (inf_le_right : C₁.U p.1 ⊓ C₂.U p.2 ≤ _))
            (inf_le_inf_right (C₂.U p.2) (leOfHom g.unop)) (a₂.1 p.2)
          have h3 := (xRes_comp (inf_le_inf_right (C₁.U p.1 ⊓ C₂.U p.2) (leOfHom g.unop))
            (inf_le_inf_left W.unop inf_le_left) (a₁.1 p.1)).symm
          have h4 := (xRes_comp (inf_le_inf_right (C₁.U p.1 ⊓ C₂.U p.2) (leOfHom g.unop))
            (inf_le_inf_left W.unop inf_le_right) (a₂.1 p.2)).symm
          exact (congrArg₂ (· * ·) (h1.trans h3) (h2.trans h4)).trans
            (map_mul (xRes (inf_le_inf_right (C₁.U p.1 ⊓ C₂.U p.2) (leOfHom g.unop))) _ _).symm }
  refine sheafifyIso _ (C₁.mul C₂).sheaf φ₀ (C₁.mul C₂).U (C₁.mul C₂).cover fun p W hW => ?_
  let _ := C₁.secModule W; let _ := C₂.secModule W; let _ := (C₁.mul C₂).secModule W
  let e₁₂ := (C₁.mul C₂).trivLinearEquiv p hW
  let eT := (TensorProduct.congr (C₁.trivLinearEquiv p.1 (hW.trans inf_le_left))
    (C₂.trivLinearEquiv p.2 (hW.trans inf_le_right))).trans (TensorProduct.lid Γ(X, W) Γ(X, W))
  have heq : (fun x => e₁₂ (show (C₁.mul C₂).secSubgroup W from φ₀.app (op W) x)) = fun x => eT x :=
    funext fun x => TensorProduct.induction_on x
      ((congrArg e₁₂ (φ₀.app (op W)).hom.map_zero).trans (e₁₂.map_zero.trans eT.map_zero.symm))
      (fun s₁ s₂ => (map_mul (xRes (le_inf le_rfl hW))
        (xRes (inf_le_inf_left W inf_le_left) (s₁.1 p.1))
        (xRes (inf_le_inf_left W inf_le_right) (s₂.1 p.2))).trans
        (congrArg₂ (· * ·) (xRes_comp _ _ _) (xRes_comp _ _ _)))
      fun a b ha hb => (congrArg e₁₂ ((φ₀.app (op W)).hom.map_add a b)).trans
        ((e₁₂.map_add _ _).trans ((congrArg₂ (· + ·) ha hb).trans (eT.map_add a b).symm))
  have hb : Function.Bijective (fun x => e₁₂ (φ₀.app (op W) x)) := heq.symm ▸ eT.bijective
  exact ⟨fun _ _ h => hb.1 (congrArg e₁₂ h), fun y =>
    let ⟨x, hx⟩ := hb.2 (e₁₂ y); ⟨x, e₁₂.injective hx⟩⟩
private noncomputable def CocycleData.tensorPowerIso {X : Scheme.{u}} {ι : Type u}
    (C : CocycleData X ι) : ∀ m : ℕ, tensorPower C.sheaf m ≅ (C.pow m).sheaf
  | 0 => (CocycleData.unitIso C.U C.cover).symm ≪≫
      (CocycleData.unit X ι C.U C.cover).refineIso (C.pow 0) id (fun _ => le_rfl) fun i j => by
        change (1 : Γ(X, C.U i ⊓ C.U j)) = xRes _ (C.g i j ^ 0).val
        rw [pow_zero]; exact (map_one _).symm
  | m + 1 => tensorSheafCongr (C.tensorPowerIso m) (Iso.refl C.sheaf) ≪≫ (C.pow m).tensorIso C ≪≫
      ((C.pow (m + 1)).refineIso ((C.pow m).mul C) (fun i => (i, i)) (fun _ => le_inf le_rfl le_rfl)
        fun i j => by
          have h : xRes (inf_le_inf (le_inf (le_rfl : C.U i ≤ C.U i) le_rfl) (le_inf le_rfl le_rfl))
              (xRes (inf_le_inf inf_le_left inf_le_left) ((C.g i j).val ^ m) *
                xRes (inf_le_inf inf_le_right inf_le_right) (C.g i j).val) =
              (C.g i j).val ^ (m + 1) := by
            rw [map_mul, xRes_comp, xRes_comp, xRes_id, xRes_id, pow_succ]
          exact h.symm).symm
private noncomputable def CocycleData.mulSame {X : Scheme.{u}} {ι : Type u}
    (C₁ C₂ : CocycleData X ι) (hU : C₁.U = C₂.U) : CocycleData X ι where
  U := C₁.U; cover := C₁.cover
  g i j := C₁.g i j * Units.map (xRes (le_of_eq (by rw [hU]))).toMonoidHom (C₂.g i j)
  diag i := Units.ext (by
    change (C₁.g i i).val * xRes _ (C₂.g i i).val = 1
    rw [C₁.diag, C₂.diag]; change 1 * xRes _ 1 = 1; simp)
  cocycle i j l := by
    change xRes _ (_ * xRes _ _) * xRes _ (_ * xRes _ _) = xRes _ (_ * xRes _ _)
    simp only [map_mul, xRes_comp]
    rw [← C₁.cocycle i j l, ← C₂.cocycle_le
      ((inf_le_left.trans inf_le_left).trans (le_of_eq (congrFun hU i)))
      ((inf_le_left.trans inf_le_right).trans (le_of_eq (congrFun hU j)))
      (inf_le_right.trans (le_of_eq (congrFun hU l)))]; ring
private noncomputable def CocycleData.tensorSameIso {X : Scheme.{u}} {ι : Type u}
    (C₁ C₂ : CocycleData X ι) (hU : C₁.U = C₂.U) :
    tensorSheaf C₁.sheaf C₂.sheaf ≅ (C₁.mulSame C₂ hU).sheaf :=
  C₁.tensorIso C₂ ≪≫ ((C₁.mulSame C₂ hU).refineIso (C₁.mul C₂) (fun i => (i, i))
    (fun i => le_inf le_rfl (le_of_eq (congrFun hU i))) fun i j => by
      have hi : C₁.U i ≤ C₁.U i ⊓ C₂.U i := le_inf le_rfl (le_of_eq (congrFun hU i))
      have hj : C₁.U j ≤ C₁.U j ⊓ C₂.U j := le_inf le_rfl (le_of_eq (congrFun hU j))
      have h : xRes (inf_le_inf hi hj)
          (xRes (inf_le_inf inf_le_left inf_le_left) (C₁.g i j).val *
            xRes (inf_le_inf inf_le_right inf_le_right) (C₂.g i j).val) =
          (C₁.g i j).val * xRes (le_of_eq (by rw [hU])) (C₂.g i j).val := by
        rw [map_mul, xRes_comp, xRes_comp, xRes_id]
      exact h.symm).symm
private noncomputable def tensorSheafUnitLeftIso {X : Scheme.{u}} {L : X.Modules}
    (hL : IsInvertibleSheaf L) : tensorSheaf (SheafOfModules.unit X.ringCatSheaf) L ≅ L := by
  let hC := exists_cocycleData_of_isInvertibleSheaf hL
  let C := hC.choose; let eL : L ≅ C.sheaf := Classical.choice hC.choose_spec
  clear_value eL; clear_value C; let Cu := CocycleData.unit X X C.U C.cover
  exact tensorSheafCongr (CocycleData.unitIso C.U C.cover).symm eL ≪≫ Cu.tensorSameIso C rfl ≪≫
    (Cu.mulSame C rfl).refineIso C id (fun _ => le_rfl)
      (fun i j => one_mul (xRes le_rfl (C.g i j).val)) ≪≫ eL.symm
private noncomputable def tensorPowerOneIso {X : Scheme.{u}} {L : X.Modules}
    (hL : IsInvertibleSheaf L) : tensorPower L 1 ≅ L := tensorSheafUnitLeftIso hL
private theorem isInvertibleSheaf_of_iso {X : Scheme.{u}} {L M : X.Modules} (e : L ≅ M)
    (hL : IsInvertibleSheaf L) : IsInvertibleSheaf M := fun x =>
  let ⟨U, hx, ⟨eU⟩⟩ := hL x; ⟨U, hx, ⟨((restrictFunctor U.ι).mapIso e).symm ≪≫ eU⟩⟩
private theorem isInvertibleSheaf_tensorSheaf {X : Scheme.{u}} {L M : X.Modules}
    (hL : IsInvertibleSheaf L) (hM : IsInvertibleSheaf M) :
    IsInvertibleSheaf (tensorSheaf L M) := by
  obtain ⟨C₁, ⟨e₁⟩⟩ := exists_cocycleData_of_isInvertibleSheaf hL
  obtain ⟨C₂, ⟨e₂⟩⟩ := exists_cocycleData_of_isInvertibleSheaf hM
  exact isInvertibleSheaf_of_iso (tensorSheafCongr e₁ e₂ ≪≫ C₁.tensorIso C₂).symm
    (C₁.mul C₂).isInvertibleSheaf
private theorem isInvertibleSheaf_tensorPower {X : Scheme.{u}} {L : X.Modules}
    (hL : IsInvertibleSheaf L) (m : ℕ) : IsInvertibleSheaf (tensorPower L m) := by
  obtain ⟨C, ⟨e⟩⟩ := exists_cocycleData_of_isInvertibleSheaf hL
  exact isInvertibleSheaf_of_iso (tensorPowerCongr e m ≪≫ C.tensorPowerIso m).symm
    (C.pow m).isInvertibleSheaf
private noncomputable def tensorPowerAddIso {X : Scheme.{u}} {L : X.Modules}
    (hL : IsInvertibleSheaf L) (a b : ℕ) :
    tensorPower L (a + b) ≅ tensorSheaf (tensorPower L a) (tensorPower L b) := by
  let hC := exists_cocycleData_of_isInvertibleSheaf hL
  let C := hC.choose; let e : L ≅ C.sheaf := Classical.choice hC.choose_spec
  clear_value e; clear_value C
  exact tensorPowerCongr e (a + b) ≪≫ C.tensorPowerIso (a + b) ≪≫
    (C.pow (a + b)).refineIso ((C.pow a).mulSame (C.pow b) rfl) id (fun _ => le_rfl) (fun i j => by
      change ((C.g i j).val ^ (a + b) : Γ(X, C.U i ⊓ C.U j)) =
        xRes le_rfl ((C.g i j).val ^ a * xRes le_rfl ((C.g i j).val ^ b))
      rw [xRes_id, xRes_id, pow_add]) ≪≫ ((C.pow a).tensorSameIso (C.pow b) rfl).symm ≪≫
    (tensorSheafCongr (tensorPowerCongr e a ≪≫ C.tensorPowerIso a)
      (tensorPowerCongr e b ≪≫ C.tensorPowerIso b)).symm
private noncomputable def tensorPowerMulIso {X : Scheme.{u}} {L : X.Modules}
    (hL : IsInvertibleSheaf L) (a b : ℕ) :
    tensorPower (tensorPower L a) b ≅ tensorPower L (a * b) := by
  let hC := exists_cocycleData_of_isInvertibleSheaf hL
  let C := hC.choose; let e : L ≅ C.sheaf := Classical.choice hC.choose_spec
  clear_value e; clear_value C
  exact tensorPowerCongr (tensorPowerCongr e a ≪≫ C.tensorPowerIso a) b ≪≫
    (C.pow a).tensorPowerIso b ≪≫ ((C.pow a).pow b).refineIso (C.pow (a * b)) id (fun _ => le_rfl)
      (fun i j => by
        change (((C.g i j).val ^ a) ^ b : Γ(X, C.U i ⊓ C.U j)) =
          xRes le_rfl ((C.g i j).val ^ (a * b))
        rw [xRes_id, pow_mul])
    ≪≫ (tensorPowerCongr e (a * b) ≪≫ C.tensorPowerIso (a * b)).symm
private noncomputable def unitHomEquivTop {X : Scheme.{u}} (M : X.Modules) :
    (SheafOfModules.unit X.ringCatSheaf ⟶ M) ≃ M.val.obj (op ⊤) where
  toFun α := α.val.app (op ⊤) (1 : Γ(X, ⊤))
  invFun m := ⟨{
    app := fun W => ModuleCat.ofHom
      { toFun := fun (r : X.ringCatSheaf.obj.obj W) =>
          r • (M.val.map (homOfLE (le_top : W.unop ≤ ⊤)).op m : M.val.obj W)
        map_add' := fun a b => add_smul a b _, map_smul' := fun a b => mul_smul a b _ }
    naturality := fun {W₁ W₂} g => ModuleCat.hom_ext (LinearMap.ext fun r => by
      refine Eq.trans ?_ (M.val.map_smul g r
        (M.val.map (homOfLE (le_top : W₁.unop ≤ ⊤)).op m)).symm
      exact congrArg (fun x : M.val.obj W₂ => X.ringCatSheaf.obj.map g r • x)
        (ConcreteCategory.congr_hom
          (M.presheaf.map_comp (homOfLE (le_top : W₁.unop ≤ ⊤)).op g) m)) }⟩
  left_inv α := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun Wop =>
    ModuleCat.hom_ext (LinearMap.ext fun r => by
      let W := Wop.unop; let oT : X.ringCatSheaf.obj.obj (op ⊤) := 1
      let oW : X.ringCatSheaf.obj.obj (op W) := 1; let r₀ : X.ringCatSheaf.obj.obj (op W) := r
      change r₀ • (M.val.map (homOfLE (le_top : W ≤ ⊤)).op (α.val.app (op ⊤) oT) :
        M.val.obj (op W)) = α.val.app (op W) r₀
      exact (congrArg (r₀ • ·) ((PresheafOfModules.naturality_apply α.val
        (homOfLE (le_top : W ≤ ⊤)).op oT).symm.trans (congrArg (α.val.app (op W))
          (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom.map_one))).trans
        (((α.val.app (op W)).hom.map_smul r₀ oW).symm.trans
          (congrArg (α.val.app (op W)) (mul_one r₀)))))
  right_inv m := by
    let m₀ : M.val.obj (op ⊤) := M.val.map (𝟙 (op ⊤)) m
    change (1 : X.ringCatSheaf.obj.obj (op ⊤)) • m₀ = m
    rw [show m₀ = m from ConcreteCategory.congr_hom (M.presheaf.map_id (op ⊤)) m, one_smul]
private noncomputable def pullbackUnitHomEquiv {X Y : Scheme.{u}} (f : X ⟶ Y) (M : X.Modules) :
    ((pullback f).obj (SheafOfModules.unit Y.ringCatSheaf) ⟶ M) ≃
      (SheafOfModules.unit X.ringCatSheaf ⟶ M) :=
  ((pullbackPushforwardAdjunction f).homEquiv _ M).trans
    ((unitHomEquivTop ((pushforward f).obj M)).trans (unitHomEquivTop M).symm)
private theorem pullbackUnitHomEquiv_symm_comp {X Y : Scheme.{u}} (f : X ⟶ Y) {M N : X.Modules}
    (β : SheafOfModules.unit X.ringCatSheaf ⟶ M) (γ : M ⟶ N) :
    (pullbackUnitHomEquiv f M).symm β ≫ γ = (pullbackUnitHomEquiv f N).symm (β ≫ γ) := by
  let adj := pullbackPushforwardAdjunction f
  let eM := (unitHomEquivTop ((pushforward f).obj M)).trans (unitHomEquivTop M).symm
  apply (adj.homEquiv _ N).injective
  refine ((congrArg (adj.homEquiv _ N)
    (adj.homEquiv_naturality_right_symm (eM.symm β) γ).symm).trans
    ((adj.homEquiv _ N).apply_symm_apply _)).trans (Eq.trans ?_
      ((adj.homEquiv _ N).apply_symm_apply _).symm)
  exact (unitHomEquivTop _).injective ((congrArg (((pushforward f).map γ).val.app (op ⊤))
    ((unitHomEquivTop _).apply_symm_apply _)).trans ((unitHomEquivTop _).apply_symm_apply _).symm)
private noncomputable def pullbackUnitIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (pullback f).obj (SheafOfModules.unit Y.ringCatSheaf) ≅
      SheafOfModules.unit X.ringCatSheaf where
  hom := (pullbackUnitHomEquiv f _).symm (𝟙 _)
  inv := pullbackUnitHomEquiv f _ (𝟙 _)
  hom_inv_id := (pullbackUnitHomEquiv_symm_comp f (𝟙 _) _).trans
    ((congrArg (pullbackUnitHomEquiv f _).symm (Category.id_comp _)).trans
      ((pullbackUnitHomEquiv f _).symm_apply_apply (𝟙 _)))
  inv_hom_id := (pullbackUnitHomEquiv f _).symm.injective
    ((pullbackUnitHomEquiv_symm_comp f (pullbackUnitHomEquiv f _ (𝟙 _)) _).symm.trans
      (by rw [Equiv.symm_apply_apply]; exact Category.id_comp _))
private theorem app_xRes {X Y : Scheme.{u}} (f : X ⟶ Y) {V₁ V₂ : Y.Opens} (h : V₂ ≤ V₁)
    (r : Γ(Y, V₁)) : xRes (fun _ hx => h hx : f ⁻¹ᵁ V₂ ≤ f ⁻¹ᵁ V₁) (f.app V₁ r) =
      f.app V₂ (xRes h r) := (ConcreteCategory.congr_hom (f.naturality (homOfLE h).op) r).symm
private noncomputable def CocycleData.pullback {X Y : Scheme.{u}} {ι : Type u}
    (C : CocycleData Y ι) (f : X ⟶ Y) : CocycleData X ι where
  U i := f ⁻¹ᵁ C.U i
  cover := top_le_iff.mp fun x _ => let ⟨i, hi⟩ := C.mem_cov (f x); Opens.mem_iSup.mpr ⟨i, hi⟩
  g i j := Units.map (f.app (C.U i ⊓ C.U j)).hom.toMonoidHom (C.g i j)
  diag i := Units.ext (by change f.app _ (C.g i i).val = 1; rw [C.diag i]; exact map_one _)
  cocycle i j l := by
    refine Eq.trans ?_ (app_xRes f (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
      (C.g i l).val).symm
    rw [← C.cocycle i j l, map_mul, ← app_xRes f inf_le_left,
      ← app_xRes f (le_inf (inf_le_left.trans inf_le_right) inf_le_right)]; rfl
private noncomputable def CocycleData.pullbackAdjHom {X Y : Scheme.{u}} {ι : Type u}
    (C : CocycleData Y ι) (f : X ⟶ Y) : C.sheaf ⟶ (pushforward f).obj (C.pullback f).sheaf := ⟨{
  app := fun V =>
    let N := ((pushforward f).obj (C.pullback f).sheaf).val.obj V
    ModuleCat.ofHom (R := Y.ringCatSheaf.obj.obj V) (X := C.sheaf.val.obj V) (Y := N)
      { toFun := fun s =>
          let s₀ : C.secSubgroup V.unop := s
          show N from (⟨fun i => f.app (V.unop ⊓ C.U i) (s₀.1 i), fun i j =>
            (app_xRes f (inf_le_inf_left V.unop inf_le_left) (s₀.1 i)).trans
              ((congrArg (f.app _) (s₀.2 i j)).trans ((map_mul _ _ _).trans (congrArg₂ (· * ·)
                (app_xRes f inf_le_right (C.g i j).val).symm
                (app_xRes f (inf_le_inf_left V.unop inf_le_right) (s₀.1 j)).symm)))⟩ :
            (C.pullback f).secSubgroup (f ⁻¹ᵁ V.unop))
        map_add' := fun _ _ => sfext fun _ => map_add _ _ _
        map_smul' := fun r s => sfext fun i => by
          let r₀ : Γ(Y, V.unop) := r; let s₀ : C.secSubgroup V.unop := s
          exact (map_mul (f.app (V.unop ⊓ C.U i)).hom (xRes inf_le_left r₀) (s₀.1 i)).trans
            (congrArg (· * f.app _ (s₀.1 i))
              (app_xRes f (inf_le_left : V.unop ⊓ C.U i ≤ _) r₀).symm) }
  naturality := fun {V₁ _} g => ModuleCat.hom_ext (LinearMap.ext fun s => sfext fun i =>
    (app_xRes f (inf_le_inf_right (C.U i) (leOfHom g.unop))
      ((show C.secSubgroup V₁.unop from s).1 i)).symm) }⟩
private noncomputable def CocycleData.pbHom {X Y : Scheme.{u}} {ι : Type u} (C : CocycleData Y ι)
    (f : X ⟶ Y) : (Scheme.Modules.pullback f).obj C.sheaf ⟶ (C.pullback f).sheaf :=
  ((pullbackPushforwardAdjunction f).homEquiv C.sheaf _).symm (C.pullbackAdjHom f)
private theorem mod_res_eqv {Z : Scheme.{u}} (U₀ : Z.Opens) (M : Z.Modules)
    (N : U₀.toScheme.Modules) (γ : (restrictFunctor U₀.ι).obj M ⟶ N) :
    ((pullbackPushforwardAdjunction U₀.ι).homEquiv M N)
      ((restrictFunctorIsoPullback U₀.ι).inv.app M ≫ γ) =
    ((restrictAdjunction U₀.ι).homEquiv M N) γ := by
  have hu := congrArg (· ≫ (pushforward U₀.ι).map ((restrictFunctorIsoPullback U₀.ι).inv.app M))
    (Adjunction.unit_leftAdjointUniq_hom_app (restrictAdjunction U₀.ι)
      (pullbackPushforwardAdjunction U₀.ι) M)
  have hi : (restrictFunctorIsoPullback U₀.ι).inv.app M = ((restrictAdjunction U₀.ι).leftAdjointUniq
    (pullbackPushforwardAdjunction U₀.ι)).inv.app M := rfl
  rw [hi, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id] at hu
  rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc, hi,
    ← (Category.comp_id _).symm.trans hu, ← Adjunction.homEquiv_unit]
private theorem mod_pbComp_eqv {S T R : Scheme.{u}} (a : S ⟶ T) (b : T ⟶ R) (M : R.Modules)
    (N : S.Modules) (β : (pullback a).obj ((pullback b).obj M) ⟶ N) :
    ((pullbackPushforwardAdjunction (a ≫ b)).homEquiv M N) ((pullbackComp a b).inv.app M ≫ β) =
    (((pullbackPushforwardAdjunction b).comp (pullbackPushforwardAdjunction a)).homEquiv M N) β ≫
      (pushforwardComp a b).hom.app N := by
  have hu := unit_conjugateEquiv ((pullbackPushforwardAdjunction b).comp
    (pullbackPushforwardAdjunction a)) (pullbackPushforwardAdjunction (a ≫ b))
    (pullbackComp a b).inv M
  rw [conjugateEquiv_pullbackComp_inv a b] at hu
  rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc, ← hu, Category.assoc,
    ← NatTrans.naturality, ← Category.assoc, ← Adjunction.homEquiv_unit]
private theorem mod_pbCongr_eqv {S R : Scheme.{u}} {g₁ g₂ : S ⟶ R} (hg : g₁ = g₂) (M : R.Modules)
    (N : S.Modules) (β : (pullback g₂).obj M ⟶ N) :
    ((pullbackPushforwardAdjunction g₁).homEquiv M N) ((pullbackCongr hg).hom.app M ≫ β) =
    ((pullbackPushforwardAdjunction g₂).homEquiv M N) β ≫ (pushforwardCongr hg.symm).hom.app N := by
  cases hg; exact (congrArg _ (Category.id_comp β)).trans (SheafOfModules.hom_ext
    (PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext (LinearMap.ext fun x =>
      ConcreteCategory.congr_hom (N.presheaf.map_id (op (g₁ ⁻¹ᵁ V.unop)))
        (((pullbackPushforwardAdjunction g₁).homEquiv M N β).val.app V x)))).symm
private theorem mod_comp₃_app {S T : Scheme.{u}} (g : S ⟶ T) {A B D : T.Modules} {E : S.Modules}
    (p : A ⟶ B) (q : B ⟶ D) (e : D ⟶ (pushforward g).obj E) (x : A.val.obj (op ⊤)) :
    (p ≫ q ≫ e).val.app (op ⊤) x = e.val.app (op ⊤) (q.val.app (op ⊤) (p.val.app (op ⊤) x)) := rfl
private theorem mod_assoc₇ {Z : Scheme.{u}} {A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ : Z.Modules}
    (f₁ : A₁ ⟶ A₂) (f₂ : A₂ ⟶ A₃) (f₃ : A₃ ⟶ A₄) (f₄ : A₄ ⟶ A₅) (f₅ : A₅ ⟶ A₆) (f₆ : A₆ ⟶ A₇)
    (f₇ : A₇ ⟶ A₈) : ((((f₁ ≫ f₂) ≫ f₃) ≫ f₄) ≫ f₅) ≫ f₆ ≫ f₇ =
      f₁ ≫ (f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆) ≫ f₇ := by simp only [Category.assoc]
private theorem mod_isIso_conj {Z : Scheme.{u}} {A B D : Z.Modules} (eS : A ≅ D) (eT : B ≅ D)
    (g : A ⟶ B) (h : eS.inv ≫ g ≫ eT.hom = 𝟙 D) : IsIso g :=
by
  rw [(Iso.eq_comp_inv eT).mpr (((Iso.inv_comp_eq eS).mp h).trans (Category.comp_id _))]
  exact IsIso.comp_isIso
private theorem CocycleData.pbIso_eval {X Y : Scheme.{u}} {ι : Type u} (C : CocycleData Y ι)
    (f : X ⟶ Y) (i₀ : ι) :
    let Ui := C.U i₀; let Wi := f ⁻¹ᵁ Ui; let fi := f.resLE Ui Wi le_rfl;
    let kH := C.pullbackAdjHom f ≫
      (pushforward f).map ((restrictAdjunction Wi.ι).unit.app (C.pullback f).sheaf) ≫
      (pushforwardComp Wi.ι f).hom.app _ ≫
      (pushforwardCongr (Scheme.Hom.resLE_comp_ι f le_rfl).symm).hom.app _ ≫
      (pushforwardComp fi Ui.ι).inv.app _
    (((C.resUnit i₀).inv ≫ ((restrictAdjunction Ui.ι).homEquiv C.sheaf _).symm kH ≫
      (pushforward fi).map ((C.pullback f).resUnit i₀).hom).val.app (op ⊤)
        (1 : Γ(Ui.toScheme, ⊤)) : Wi.toScheme.ringCatSheaf.obj.obj (op ⊤)) =
      (1 : Γ(Wi.toScheme, ⊤)) := by
  intro Ui Wi fi kH
  let u1 : Ui.toScheme.ringCatSheaf.obj.obj (op ⊤) := (1 : Γ(Ui.toScheme, ⊤))
  let rhs := ((restrictAdjunction Ui.ι).homEquiv C.sheaf _).symm kH
  let s0 := (C.resUnit i₀).inv.val.app (op ⊤) u1; let s1 := rhs.val.app (op ⊤) s0
  have hc : (((C.resUnit i₀).inv ≫ rhs ≫
      (pushforward fi).map ((C.pullback f).resUnit i₀).hom).val.app (op ⊤) u1 :
      Wi.toScheme.ringCatSheaf.obj.obj (op ⊤)) =
      (Wi.ι.appIso (fi ⁻¹ᵁ ⊤)).hom (xRes (le_inf le_rfl (Wi.ι_image_le (fi ⁻¹ᵁ ⊤))) (s1.1 i₀)) :=
    mod_comp₃_app fi (C.resUnit i₀).inv rhs
      ((pushforward fi).map ((C.pullback f).resUnit i₀).hom) u1
  have hs0 : s0.1 i₀ = 1 := by
    change xRes _ (C.g i₀ i₀).val * xRes _ ((Ui.ι.appIso ⊤).inv 1) = 1
    rw [C.diag i₀, Units.val_one, map_one, one_mul, (Ui.ι.appIso ⊤).inv.hom.map_one, map_one]
  let t0 : (C.pullback f).secSubgroup _ := (C.pullbackAdjHom f).val.app (op (Ui.ι ''ᵁ ⊤)) s0
  let t1 : (C.pullback f).secSubgroup _ := ((pushforward f).map
    ((restrictAdjunction Wi.ι).unit.app (C.pullback f).sheaf)).val.app (op (Ui.ι ''ᵁ ⊤)) t0
  let t2 : (C.pullback f).secSubgroup _ := ((pushforwardCongr
    (Scheme.Hom.resLE_comp_ι f le_rfl).symm).hom.app
    ((restrictFunctor Wi.ι).obj (C.pullback f).sheaf)).val.app (op (Ui.ι ''ᵁ ⊤)) t1
  have hs1e : s1 = (((restrictAdjunction Ui.ι).counit.app ((pushforward fi).obj
    ((restrictFunctor Wi.ι).obj (C.pullback f).sheaf))).val.app (op ⊤)) t2 := rfl
  have ht0 : t0.1 i₀ = 1 := by change (f.app _).hom (s0.1 i₀) = 1; rw [hs0, map_one]
  have ht1 : t1.1 i₀ = 1 := by change xRes _ (t0.1 i₀) = 1; rw [ht0, map_one]
  have ht2 : t2.1 i₀ = 1 := by change xRes _ (t1.1 i₀) = 1; rw [ht1, map_one]
  have hs1 : s1.1 i₀ = 1 := by rw [hs1e]; change xRes _ (t2.1 i₀) = 1; rw [ht2, map_one]
  clear_value s1; clear hs1e ht2 ht1 ht0 hs0 t2 t1 t0
  exact hc.trans ((congrArg (Wi.ι.appIso (fi ⁻¹ᵁ ⊤)).hom
    ((congrArg _ hs1).trans (map_one (xRes _)))).trans (Wi.ι.appIso (fi ⁻¹ᵁ ⊤)).hom.hom.map_one)
private theorem CocycleData.isIso_pbHom {X Y : Scheme.{u}} {ι : Type u} (C : CocycleData Y ι)
    (f : X ⟶ Y) : IsIso (C.pbHom f) :=
  let ψ := C.pbHom f
  mod_isIso_res ψ (C.pullback f).U (C.pullback f).cover fun i₀ => by
    let Ui := C.U i₀; let Wi := f ⁻¹ᵁ Ui; let fi := f.resLE Ui Wi le_rfl
    have hf : Wi.ι ≫ f = fi ≫ Ui.ι := (Scheme.Hom.resLE_comp_ι f le_rfl).symm
    let rU := restrictFunctorIsoPullback Ui.ι; let rW := restrictFunctorIsoPullback Wi.ι
    let eP := rW.app _ ≪≫ (pullbackComp Wi.ι f).app C.sheaf ≪≫ (pullbackCongr hf).app C.sheaf ≪≫
      (pullbackComp fi Ui.ι).symm.app C.sheaf ≪≫ (Scheme.Modules.pullback fi).mapIso
        (rU.symm.app C.sheaf ≪≫ C.resUnit i₀)
    let eT := (C.pullback f).resUnit i₀
    refine mod_isIso_conj (eP ≪≫ pullbackUnitIso fi) eT ((restrictFunctor Wi.ι).map ψ)
      ((unitHomEquivTop _).injective ?_)
    let α := (eP ≪≫ pullbackUnitIso fi).inv ≫ (restrictFunctor Wi.ι).map ψ ≫ eT.hom
    let lH := (C.resUnit i₀).inv ≫ rU.hom.app C.sheaf
    let mH := (pullbackComp fi Ui.ι).hom.app C.sheaf ≫ (pullbackCongr hf.symm).hom.app C.sheaf ≫
      (pullbackComp Wi.ι f).inv.app C.sheaf ≫ rW.inv.app _ ≫ (restrictFunctor Wi.ι).map ψ
    have hp' : (pullbackUnitHomEquiv fi _).symm α =
        (Scheme.Modules.pullback fi).map lH ≫ (mH ≫ eT.hom) := by
      refine ((pullbackUnitHomEquiv_symm_comp fi (𝟙 _) α).trans
        (congrArg (pullbackUnitHomEquiv fi _).symm (Category.id_comp α))).symm.trans
        ((Iso.hom_inv_id_assoc (pullbackUnitIso fi)
          (eP.inv ≫ (restrictFunctor Wi.ι).map ψ ≫ eT.hom)).trans ?_)
      have hm : ((Scheme.Modules.pullback fi).mapIso (rU.symm.app C.sheaf ≪≫ C.resUnit i₀)).inv =
        (Scheme.Modules.pullback fi).map lH := rfl
      have hcg : ∀ {g₁ g₂ : Wi.toScheme ⟶ Y} (h : g₁ = g₂),
          (pullbackCongr h).inv.app C.sheaf = (pullbackCongr h.symm).hom.app C.sheaf := by
        rintro _ _ rfl; rfl
      dsimp only [eP, Iso.trans_inv, Iso.app_inv, Iso.symm_inv]; rw [hm, hcg hf]
      exact mod_assoc₇ _ _ _ _ _ _ _
    change unitHomEquivTop _ α = unitHomEquivTop _ (𝟙 _)
    have hl : lH = (C.resUnit i₀).inv ≫ rU.hom.app C.sheaf := rfl
    have heT : eT = (C.pullback f).resUnit i₀ := rfl
    clear_value α eP eT lH; let aFi := pullbackPushforwardAdjunction fi
    have hα : (unitHomEquivTop _ α : Wi.toScheme.ringCatSheaf.obj.obj (op ⊤)) =
        ((aFi.homEquiv _ _) ((pullbackUnitHomEquiv fi _).symm α)).val.app (op ⊤)
          (1 : Ui.toScheme.ringCatSheaf.obj.obj (op ⊤)) := by
      have h1 : (aFi.homEquiv _ _) ((pullbackUnitHomEquiv fi _).symm α) =
          (unitHomEquivTop ((pushforward fi).obj
            (SheafOfModules.unit Wi.toScheme.ringCatSheaf))).symm
            (unitHomEquivTop (SheafOfModules.unit Wi.toScheme.ringCatSheaf) α) :=
        (aFi.homEquiv _ _).apply_symm_apply _
      exact ((congrArg _ h1).trans ((unitHomEquivTop _).apply_symm_apply _)).symm
    have hn : (aFi.homEquiv _ _) ((pullbackUnitHomEquiv fi _).symm α) =
        lH ≫ (aFi.homEquiv _ _) mH ≫ (pushforward fi).map eT.hom :=
      (congrArg (aFi.homEquiv _ _) hp').trans ((aFi.homEquiv_naturality_left lH _).trans
        (congrArg (lH ≫ ·) (aFi.homEquiv_naturality_right mH eT.hom)))
    clear hp' eP; let aW := restrictAdjunction Wi.ι; let aF := pullbackPushforwardAdjunction f
    let kH := C.pullbackAdjHom f ≫ (pushforward f).map (aW.unit.app (C.pullback f).sheaf) ≫
      (pushforwardComp Wi.ι f).hom.app _ ≫ (pushforwardCongr hf).hom.app _ ≫
      (pushforwardComp fi Ui.ι).inv.app _
    have hm : (aFi.homEquiv _ _) mH = rU.inv.app C.sheaf ≫
        ((restrictAdjunction Ui.ι).homEquiv C.sheaf _).symm kH := by
      apply ((pullbackPushforwardAdjunction Ui.ι).homEquiv C.sheaf _).injective
      dsimp only [rU]; rw [mod_res_eqv Ui, Equiv.apply_symm_apply]
      change (((pullbackPushforwardAdjunction Ui.ι).comp aFi).homEquiv C.sheaf _) mH = kH
      have h0 := mod_pbComp_eqv fi Ui.ι C.sheaf _ mH
      dsimp only [mH] at h0; rw [Iso.inv_hom_id_app_assoc] at h0
      have h1 := congrArg (· ≫ (pushforwardComp fi Ui.ι).inv.app _) h0.symm
      rw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id] at h1
      rw [h1, mod_pbCongr_eqv hf.symm, mod_pbComp_eqv Wi.ι f]
      simp only [Adjunction.comp_homEquiv, Equiv.trans_apply, rW, mod_res_eqv Wi]
      have hW : (aW.homEquiv _ _) ((restrictFunctor Wi.ι).map ψ) =
          ψ ≫ aW.unit.app (C.pullback f).sheaf :=
        (Adjunction.homEquiv_unit _ _ _ _).trans (aW.unit.naturality ψ).symm
      rw [hW, aF.homEquiv_naturality_right, show (aF.homEquiv C.sheaf _) ψ = C.pullbackAdjHom f from
        Equiv.apply_symm_apply _ _]
      dsimp only [kH]; simp only [Category.assoc]
    exact hα.trans ((congrArg (fun k => k.val.app (op ⊤)
      (1 : Ui.toScheme.ringCatSheaf.obj.obj (op ⊤))) (hn.trans ((congrArg (· ≫ _) hl).trans
        ((Category.assoc _ _ _).trans (congrArg _ (by
          rw [hm, heT, ← Category.assoc, Iso.hom_inv_id_app_assoc])))))).trans
      (C.pbIso_eval f i₀))
private noncomputable def CocycleData.pullbackIso {X Y : Scheme.{u}} {ι : Type u}
    (C : CocycleData Y ι) (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).obj C.sheaf ≅ (C.pullback f).sheaf :=
  @asIso _ _ _ _ (C.pbHom f) (C.isIso_pbHom f)
end S1b

section S1cA
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
private theorem specMap_appTop_ΓSpecIso_inv {A B : Type u} [CommRing A] [CommRing B] (g : A →+* B)
    (a : A) : (Spec.map (CommRingCat.ofHom g)).appTop ((Scheme.ΓSpecIso (.of A)).inv a) =
      (Scheme.ΓSpecIso (.of B)).inv (g a) :=
  (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom g)) a).symm
private theorem scheme_comp_app_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens)
    (r : Γ(Z, U)) : (f ≫ g).app U r = f.app (g ⁻¹ᵁ U) (g.app U r) := rfl
private noncomputable def pullbackTensorIso {X Y : Scheme.{u}} (f : X ⟶ Y) {L M : Y.Modules}
    (hL : IsInvertibleSheaf L) (hM : IsInvertibleSheaf M) :
    (pullback f).obj (tensorSheaf L M) ≅ tensorSheaf ((pullback f).obj L) ((pullback f).obj M) := by
  let h1 := exists_cocycleData_of_isInvertibleSheaf hL
  let C₁ := h1.choose; let e₁ : L ≅ C₁.sheaf := Classical.choice h1.choose_spec
  let h2 := exists_cocycleData_of_isInvertibleSheaf hM
  let C₂ := h2.choose; let e₂ : M ≅ C₂.sheaf := Classical.choice h2.choose_spec
  clear_value e₁ e₂; clear_value C₁ C₂
  exact (pullback f).mapIso (tensorSheafCongr e₁ e₂ ≪≫ C₁.tensorIso C₂) ≪≫
    (C₁.mul C₂).pullbackIso f ≪≫
    ((C₁.mul C₂).pullback f).refineIso ((C₁.pullback f).mul (C₂.pullback f)) id (fun _ => le_rfl)
      (fun p q => (map_mul (f.app ((C₁.mul C₂).U p ⊓ (C₁.mul C₂).U q)).hom
        (xRes (inf_le_inf inf_le_left inf_le_left) (C₁.g p.1 q.1).val)
        (xRes (inf_le_inf inf_le_right inf_le_right) (C₂.g p.2 q.2).val)).trans
        ((congrArg₂ (· * ·) (app_xRes f (inf_le_inf inf_le_left inf_le_left) _).symm
          (app_xRes f (inf_le_inf inf_le_right inf_le_right) _).symm).trans (xRes_id _).symm)) ≪≫
    ((C₁.pullback f).tensorIso (C₂.pullback f)).symm ≪≫
    (tensorSheafCongr ((pullback f).mapIso e₁ ≪≫ C₁.pullbackIso f)
      ((pullback f).mapIso e₂ ≪≫ C₂.pullbackIso f)).symm
private noncomputable def pullbackTensorPowerIso {X Y : Scheme.{u}} (f : X ⟶ Y) {L : Y.Modules}
    (hL : IsInvertibleSheaf L) (m : ℕ) :
    (pullback f).obj (tensorPower L m) ≅ tensorPower ((pullback f).obj L) m := by
  let h1 := exists_cocycleData_of_isInvertibleSheaf hL
  let C := h1.choose; let e : L ≅ C.sheaf := Classical.choice h1.choose_spec
  clear_value e; clear_value C
  exact (pullback f).mapIso (tensorPowerCongr e m ≪≫ C.tensorPowerIso m) ≪≫
    (C.pow m).pullbackIso f ≪≫ ((C.pow m).pullback f).refineIso ((C.pullback f).pow m) id
      (fun _ => le_rfl) (fun i j => by
        change f.app _ ((C.g i j).val ^ m) = xRes _ (f.app _ (C.g i j).val ^ m)
        rw [map_pow, xRes_id]) ≪≫ ((C.pullback f).tensorPowerIso m).symm ≪≫
    (tensorPowerCongr ((pullback f).mapIso e ≪≫ C.pullbackIso f) m).symm
private noncomputable def CocycleData.mkGlobalSection {X : Scheme.{u}} {ι : Type u}
    (C : CocycleData X ι) (s : ∀ i : ι, Γ(X, C.U i))
    (hs : ∀ i j : ι, xRes inf_le_left (s i) = (C.g i j).val * xRes inf_le_right (s j)) :
    SheafOfModules.unit X.ringCatSheaf ⟶ C.sheaf :=
  (unitHomEquivTop C.sheaf).symm (show C.sheaf.val.obj (op ⊤) from
    (⟨fun i => xRes inf_le_right (s i), fun i j => by
      simp only [xRes_comp]; simpa only [map_mul, xRes_comp] using
        congrArg (xRes (inf_le_right : ⊤ ⊓ (C.U i ⊓ C.U j) ≤ C.U i ⊓ C.U j)) (hs i j)⟩ :
      C.secSubgroup ⊤))
private noncomputable def CocycleData.ofGlobalSection {X : Scheme.{u}} {ι : Type u}
    (C : CocycleData X ι) (σ : SheafOfModules.unit X.ringCatSheaf ⟶ C.sheaf) (i : ι) :
    Γ(X, C.U i) :=
  xRes (le_inf le_top le_rfl)
    ((show C.secSubgroup ⊤ from σ.val.app (op ⊤) (1 : X.ringCatSheaf.obj.obj (op ⊤))).1 i)
private theorem CocycleData.ofGlobalSection_cocycle {X : Scheme.{u}} {ι : Type u}
    (C : CocycleData X ι) (σ : SheafOfModules.unit X.ringCatSheaf ⟶ C.sheaf) (i j : ι) :
    xRes inf_le_left (C.ofGlobalSection σ i) =
      (C.g i j).val * xRes inf_le_right (C.ofGlobalSection σ j) := by
  dsimp only [ofGlobalSection]; rw [xRes_comp, xRes_comp]
  simpa only [xRes_id] using C.isSec_le
    (show C.secSubgroup ⊤ from σ.val.app (op ⊤) (1 : X.ringCatSheaf.obj.obj (op ⊤))).2
    le_top inf_le_left inf_le_right
private theorem CocycleData.isIso_res_mkGlob {X : Scheme.{u}} {ι : Type u} (C : CocycleData X ι)
    (s : ∀ i, Γ(X, C.U i)) (hs : C.GSec s) (i₀ : ι) {W : X.Opens} (hW : W ≤ C.U i₀) :
    IsIso ((restrictFunctor W.ι).map (C.mkGlobalSection s hs)) ↔ IsUnit (xRes hW (s i₀)) := by
  let σ := C.mkGlobalSection s hs
  refine ⟨fun hi => ?_, fun ⟨u, hu⟩ => ?_⟩
  · have _ := hi; have hWt : W.ι ''ᵁ ⊤ = W := by simp
    obtain ⟨r, hr⟩ := ((ConcreteCategory.isIso_iff_bijective
      (((restrictFunctor W.ι).map σ).app ⊤)).mp inferInstance).2
      (show C.sheaf.val.obj (op (W.ι ''ᵁ ⊤)) from C.trivSec i₀ (hWt.symm ▸ hW) 1)
    let r₀ : Γ(X, W.ι ''ᵁ ⊤) := r
    have hri := congrFun (congrArg Subtype.val (show (show C.secSubgroup _ from
      σ.val.app (op (W.ι ''ᵁ ⊤)) r) = C.trivSec i₀ (hWt.symm ▸ hW) 1 from hr)) i₀
    rw [show (show C.secSubgroup _ from σ.val.app (op (W.ι ''ᵁ ⊤)) r).1 i₀ =
      xRes inf_le_left r₀ * xRes inf_le_right (s i₀) from congrArg (xRes inf_le_left r₀ * ·)
        (xRes_comp (inf_le_inf_right _ (le_top : W.ι ''ᵁ ⊤ ≤ ⊤))
          (inf_le_right : ⊤ ⊓ C.U i₀ ≤ _) (s i₀))] at hri
    have hp := congrArg (xRes (le_inf (le_of_eq hWt.symm) hW)) hri
    dsimp only [trivSec] at hp; simp only [map_mul, xRes_comp, C.diag i₀] at hp
    change xRes _ r₀ * xRes hW (s i₀) = xRes _ 1 * xRes _ 1 at hp
    rw [map_one, map_one, one_mul] at hp; exact .of_mul_eq_one _ ((mul_comm _ _).trans hp)
  · rw [Scheme.Modules.Hom.isIso_iff_isIso_app]; intro V; rw [ConcreteCategory.isIso_iff_bijective]
    let Z := W.ι ''ᵁ V; have hZW := W.ι_image_le V; have hZ := hZW.trans hW
    let _ := C.secModule Z; let e₀ := C.trivLinearEquiv i₀ hZ
    have hm1 : xRes hZW u.inv * xRes hZ (s i₀) = 1 := by
      rw [← xRes_comp hZW hW, ← hu, ← map_mul, u.inv_val, map_one]
    have hm2 : xRes hZ (s i₀) * xRes hZW u.inv = 1 := (mul_comm _ _).trans hm1
    have ha (r : X.ringCatSheaf.obj.obj (op Z)) :
        e₀ (show C.secSubgroup Z from σ.val.app (op Z) r) =
          (show Γ(X, Z) from r) * xRes hZ (s i₀) :=
      (map_mul (xRes (le_inf le_rfl hZ)) (xRes inf_le_left (show Γ(X, Z) from r))
        (xRes (inf_le_inf_right _ (le_top : Z ≤ ⊤)) (xRes inf_le_right (s i₀)))).trans
        (congrArg₂ (· * ·) ((xRes_comp _ _ _).trans (xRes_id _))
          ((xRes_comp (le_inf le_rfl hZ) (inf_le_inf_right _ (le_top : Z ≤ ⊤))
            (xRes (inf_le_right : ⊤ ⊓ C.U i₀ ≤ _) (s i₀))).trans
            (xRes_comp (le_inf le_top hZ) (inf_le_right : ⊤ ⊓ C.U i₀ ≤ _) (s i₀))))
    refine ⟨fun r₁ r₂ he => ?_, fun t => ?_⟩
    · let a : Γ(X, Z) := r₁; let b : Γ(X, Z) := r₂
      have h1 : a * xRes hZ (s i₀) = b * xRes hZ (s i₀) := (ha r₁).symm.trans
        ((congrArg (fun x => e₀ (show C.secSubgroup Z from x)) he).trans (ha r₂))
      change a = b; rw [← mul_one a, ← hm2, ← mul_assoc, h1, mul_assoc, hm2, mul_one]
    · let r₀ : X.ringCatSheaf.obj.obj (op Z) := e₀ (show C.secSubgroup Z from t) * xRes hZW u.inv
      refine ⟨r₀, e₀.injective ?_⟩
      change e₀ (show C.secSubgroup Z from σ.val.app (op Z) r₀) = _
      rw [ha, mul_assoc, hm1, mul_one]
private theorem CocycleData.isFinitelyGloballyGenerated_iff {X : Scheme.{u}} {ι : Type u}
    (C : CocycleData X ι) : IsFinitelyGloballyGenerated C.sheaf ↔
      ∃ (n : ℕ) (s : Fin n → ∀ i : ι, Γ(X, C.U i)),
        (∀ l i j, xRes inf_le_left (s l i) = (C.g i j).val * xRes inf_le_right (s l j)) ∧
        ∀ (i : ι) (x : X), x ∈ C.U i → ∃ l : Fin n, x ∈ X.basicOpen (s l i) := by
  refine ⟨fun ⟨n, σ, hσ⟩ => ⟨n, fun l => C.ofGlobalSection (σ l),
    fun l => C.ofGlobalSection_cocycle (σ l), fun i x hxi => ?_⟩,
    fun ⟨n, s, hs, hc⟩ => ⟨n, fun l => C.mkGlobalSection (s l) (hs l), fun x =>
      let ⟨i, hxi⟩ := C.mem_cov x; let ⟨l, hxl⟩ := hc i x hxi;
      ⟨l, X.basicOpen (s l i), hxl, (C.isIso_res_mkGlob (s l) (hs l) i (X.basicOpen_le _)).mpr
        (RingedSpace.isUnit_res_basicOpen X.toRingedSpace (s l i))⟩⟩⟩
  obtain ⟨l, W, hxW, hiso⟩ := hσ x; have _ := hiso; let Z := W ⊓ C.U i
  have hZi : IsIso ((restrictFunctor Z.ι).map (σ l)) := by
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]; intro V
    let V' := X.homOfLE (inf_le_left : Z ≤ W) ''ᵁ V
    have hb : Function.Bijective ((σ l).val.app (op (W.ι ''ᵁ V'))) :=
      (ConcreteCategory.isIso_iff_bijective (((restrictFunctor W.ι).map (σ l)).app V')).mp
        inferInstance
    rw [show W.ι ''ᵁ V' = Z.ι ''ᵁ V from Opens.ext (by
      simp only [V', Scheme.Hom.coe_image, ← Set.image_comp]
      exact congrArg (· '' (V : Set Z)) (funext fun a => congrFun (congrArg
        (fun g : Z.toScheme ⟶ X => (g : Z → X)) (X.homOfLE_ι (inf_le_left : Z ≤ W))) a))] at hb
    exact (ConcreteCategory.isIso_iff_bijective _).mpr hb
  have heq : σ l = C.mkGlobalSection (C.ofGlobalSection (σ l)) (C.ofGlobalSection_cocycle (σ l)) :=
    (unitHomEquivTop C.sheaf).injective ((Subtype.ext (funext fun _ => by
      dsimp only [ofGlobalSection]; rw [xRes_comp, xRes_id]; rfl)).trans
      ((unitHomEquivTop C.sheaf).apply_symm_apply _).symm)
  have hxZ : x ∈ X.toRingedSpace.basicOpen (xRes (inf_le_right : Z ≤ C.U i)
      (C.ofGlobalSection (σ l) i)) := by
    rw [RingedSpace.basicOpen_of_isUnit _
      ((C.isIso_res_mkGlob (C.ofGlobalSection (σ l)) (C.ofGlobalSection_cocycle (σ l)) i
        inf_le_right).mp (by rwa [← heq]))]; exact ⟨hxW, hxi⟩
  change x ∈ X.basicOpen _ at hxZ; rw [xRes_apply, Scheme.basicOpen_res] at hxZ; exact ⟨l, hxZ.2⟩
private theorem isFinitelyGloballyGenerated_of_iso {X : Scheme.{u}} {L M : X.Modules} (e : L ≅ M)
    (hL : IsFinitelyGloballyGenerated L) : IsFinitelyGloballyGenerated M :=
  let ⟨n, σ, hσ⟩ := hL; ⟨n, fun l => σ l ≫ e.hom, fun x => by
    obtain ⟨l, U, hxU, hi⟩ := hσ x; have _ := hi
    exact ⟨l, U, hxU, ((restrictFunctor U.ι).map_comp (σ l) e.hom).symm ▸ IsIso.comp_isIso⟩⟩
private theorem specEquiv_isIso {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) :
    IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) :=
  ⟨Spec.map (CommRingCat.ofHom e.symm.toRingHom), by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show e.toRingHom.comp e.symm.toRingHom = RingHom.id B from RingHom.ext e.right_inv,
      CommRingCat.ofHom_id, Spec.map_id], by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show e.symm.toRingHom.comp e.toRingHom = RingHom.id A from RingHom.ext e.left_inv,
      CommRingCat.ofHom_id, Spec.map_id]⟩
end S1cA
section S1cB
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace HomogeneousLocalization MvPolynomial
private noncomputable instance pGA (k : Type u) [CommRing k] (n : ℕ) :
    GradedAlgebra (polyGrading k n) := gradedAlgebra
private theorem polyX_mem_one (k : Type u) [CommRing k] (n : ℕ) (i : Fin (n + 1)) :
    (X i : MvPolynomial (Fin (n + 1)) k) ∈ polyGrading k n 1 := isHomogeneous_X k i
private noncomputable def deg0Equiv (k : Type u) [CommRing k] (n : ℕ) :
    k ≃+* polyGrading k n 0 :=
  { toFun := fun r => ⟨C r, isHomogeneous_C (Fin (n + 1)) r⟩, invFun := fun f => constantCoeff f.1
    left_inv := fun r => constantCoeff_C (σ := Fin (n + 1)) r
    right_inv := fun f => Subtype.ext (MvPolynomial.ext _ _ fun m => by
      by_cases hm : m = 0
      · subst hm; simp [constantCoeff_eq]
      · rw [coeff_C, if_neg (Ne.symm hm)]; by_contra hne
        have hd : ∑ l ∈ m.support, m l = 0 := by
          simpa [IsHomogeneous, Finsupp.weight_apply, Finsupp.linearCombination_apply, Finsupp.sum,
            smul_eq_mul, mul_one] using f.2 (Ne.symm hne)
        obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
          by_contra h; exact hm (Finsupp.ext fun j => Classical.not_not.mp fun h' => h ⟨j, h'⟩)
        have := lt_of_lt_of_le (Nat.pos_of_ne_zero hj)
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj))
        omega)
    map_mul' := fun _ _ => Subtype.ext C_mul, map_add' := fun _ _ => Subtype.ext C_add }
private theorem adjoin_X_top (k : Type u) [CommRing k] (n : ℕ) :
    Algebra.adjoin (polyGrading k n 0) (Set.range (X : Fin (n + 1) → MvPolynomial _ k)) = ⊤ :=
  top_le_iff.mp fun p _ => MvPolynomial.induction_on p
    (fun r => Subalgebra.algebraMap_mem _ (deg0Equiv k n r)) (fun _ _ => Subalgebra.add_mem _)
    fun _ j hp => Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨j, rfl⟩)
private theorem isProper_projectiveSpaceToSpec (k : Type u) [CommRing k] (n : ℕ) :
    IsProper (projectiveSpaceToSpec k n) := by
  have _ : Algebra.FiniteType (polyGrading k n 0) (MvPolynomial (Fin (n + 1)) k) :=
    ⟨Subalgebra.fg_def.mpr ⟨Set.range X, Set.finite_range _, adjoin_X_top k n⟩⟩
  have _ := specEquiv_isIso (deg0Equiv k n)
  exact MorphismProperty.comp_mem @IsProper (Proj.toSpecZero (polyGrading k n))
    (Spec.map (CommRingCat.ofHom (deg0Equiv k n).toRingHom)) inferInstance inferInstance
private noncomputable def projChart (k : Type u) [CommRing k] (n : ℕ) (i : Fin (n + 1)) :
    (projectiveSpace k n).Opens := Proj.basicOpen (polyGrading k n) (X i)
private theorem iSup_projChart (k : Type u) [CommRing k] (n : ℕ) :
    (⨆ i : Fin (n + 1), projChart k n i) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' (polyGrading k n) X
    (fun i => ⟨1, polyX_mem_one k n i⟩) (adjoin_X_top k n)
private noncomputable def projAwayCoord (k : Type u) [CommRing k] (n : ℕ) (i j : Fin (n + 1)) :
    Away (polyGrading k n) (X i) :=
  Away.mk (polyGrading k n) (polyX_mem_one k n i) 1 (X j)
    (by simpa only [one_smul] using polyX_mem_one k n j)
private theorem coord_self (k : Type u) [CommRing k] (n : ℕ) (j : Fin (n + 1)) :
    projAwayCoord k n j j = 1 :=
  val_injective _ (by
    simp only [projAwayCoord, Away.val_mk, pow_one, val_one]
    exact @Localization.mk_self _ _ (Submonoid.powers (X j)) ⟨X j, 1, pow_one _⟩)
private noncomputable def awayBase (k : Type u) [CommRing k] (n : ℕ)
    (f : MvPolynomial (Fin (n + 1)) k) : k →+* Away (polyGrading k n) f :=
  (fromZeroRingHom (polyGrading k n) (Submonoid.powers f)).comp (deg0Equiv k n).toRingHom
private theorem chartToAway_bij (k : Type u) [CommRing k] (n : ℕ) (i : Fin (n + 1)) :
    Function.Bijective (eval₂Hom (awayBase k n (X i))
      fun j : {j : Fin (n + 1) // j ≠ i} => projAwayCoord k n i j.1) := by
  let G := polyGrading k n
  let S := Submonoid.powers (X i : MvPolynomial (Fin (n + 1)) k)
  let A := Away G (X i); let P := MvPolynomial {j : Fin (n + 1) // j ≠ i} k
  let toA : P →+* A := eval₂Hom (awayBase k n (X i)) fun j => projAwayCoord k n i j.1
  let dh : MvPolynomial (Fin (n + 1)) k →+* P :=
    eval₂Hom C fun j => if h : j = i then 1 else X ⟨j, h⟩
  have hdp (m : ℕ) : dh (X i ^ m) = 1 := by rw [map_pow, show dh (X i) = 1 by simp [dh], one_pow]
  let fL : Localization S →+* P :=
    IsLocalization.lift (g := dh) fun y : S => by
      rcases y.2 with ⟨m, hm⟩; rw [← hm, hdp m]; exact isUnit_one
  let frA : A →+* P := fL.comp (algebraMap A (Localization S))
  have hpX (m : ℕ) : (X i : MvPolynomial (Fin (n + 1)) k) ^ m ∈ G m := by
    simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded m (polyX_mem_one k n i)
  have hmP (m : ℕ) : (X i : MvPolynomial (Fin (n + 1)) k) ^ m ∈ S := ⟨m, rfl⟩
  have hfmk (d : ℕ) (r : MvPolynomial (Fin (n + 1)) k) (hr : r ∈ G d) (m : ℕ)
      (hdm : (X i : MvPolynomial _ k) ^ m ∈ G d) (hm : (X i : MvPolynomial _ k) ^ m ∈ S) :
      frA (mk ⟨d, ⟨r, hr⟩, ⟨X i ^ m, hdm⟩, hm⟩) = dh r := by
    change fL (Localization.mk r ⟨X i ^ m, hm⟩) = dh r; rw [Localization.mk_eq_mk']
    exact (IsLocalization.lift_mk'_spec _ _ _ _).mpr (by rw [hdp m, one_mul])
  have hL (p : P) : frA (toA p) = p := RingHom.congr_fun
    (ringHom_ext (fun r => by
      have hc : toA (C r) = mk ⟨0, ⟨C r, isHomogeneous_C _ r⟩, ⟨X i ^ 0, hpX 0⟩, hmP 0⟩ :=
        val_injective _ (by
          rw [show toA (C r) = awayBase k n (X i) r from eval₂Hom_C _ _ r, val_mk]
          simp only [awayBase, RingHom.comp_apply, fromZeroRingHom, pow_zero]; rfl)
      exact (congrArg frA hc).trans ((hfmk 0 _ _ 0 _ _).trans (by simp [dh]))) (fun j => by
      have hx : toA (X j) = mk ⟨1, ⟨X j.1, polyX_mem_one k n j.1⟩, ⟨X i ^ 1, hpX 1⟩, hmP 1⟩ :=
        val_injective _ (by rw [show toA (X j) = projAwayCoord k n i j.1 from eval₂Hom_X' _ _ j,
          projAwayCoord, Away.val_mk, val_mk])
      exact (congrArg frA hx).trans ((hfmk 1 _ _ 1 _ _).trans
        ((eval₂Hom_X' C _ j.1).trans (dif_neg j.2)))) : frA.comp toA = RingHom.id P) p
  have htH (d : ℕ) (r : MvPolynomial (Fin (n + 1)) k) (hr : r.IsHomogeneous d) :
      toA (dh r) = mk ⟨d, ⟨r, hr⟩, ⟨X i ^ d, hpX d⟩, hmP d⟩ := val_injective _ (by
    conv_lhs => rw [as_sum r]
    have hmon : ∀ m ∈ r.support, (toA (dh (monomial m (r.coeff m)))).val =
        Localization.mk (monomial m (r.coeff m)) (⟨X i ^ d, hmP d⟩ : S) := fun m hm => by
      have hw := hr (MvPolynomial.mem_support_iff.mp hm)
      simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at hw
      have hmd : ∑ j, m j = d := (Finset.sum_subset (Finset.subset_univ _) fun _ _ h =>
        Finsupp.notMem_support_iff.mp h).symm.trans hw
      conv_lhs => rw [monomial_eq, map_mul, map_mul]
      have hC : toA (dh (C (r.coeff m))) = awayBase k n (X i) (r.coeff m) :=
        (congrArg toA (eval₂Hom_C _ _ _)).trans (eval₂Hom_C _ _ _)
      rw [hC, show
        toA (dh (m.prod fun j e => X j ^ e)) = ∏ j, projAwayCoord k n i j ^ m j by
          rw [Finsupp.prod, map_prod, map_prod, Finset.prod_congr rfl (g := fun j =>
            projAwayCoord k n i j ^ m j) fun j _ => by
            rw [map_pow, map_pow]; refine congrArg (· ^ m j) ?_
            simp only [dh, eval₂Hom_X']; split_ifs with hji
            · subst hji; rw [map_one, coord_self]
            · exact eval₂Hom_X' (awayBase k n (X i)) (fun l : {l // l ≠ i} =>
                projAwayCoord k n i l.1) ⟨j, hji⟩]
          exact Finset.prod_subset (Finset.subset_univ _) fun _ _ h => by
            rw [Finsupp.notMem_support_iff.mp h, pow_zero]]
      have hlp (F : Finset (Fin (n + 1))) : (∏ j ∈ F, projAwayCoord k n i j ^ m j).val =
          Localization.mk (∏ j ∈ F, (X j : MvPolynomial _ k) ^ m j)
            (⟨X i ^ ∑ j ∈ F, m j, _, rfl⟩ : S) := by
        induction F using Finset.induction_on with
        | empty =>
          rw [Finset.prod_empty, Finset.prod_empty, Finset.sum_empty, val_one]
          exact Localization.mk_one.symm
        | @insert j F hj ih =>
          rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj, val_mul, ih,
            val_pow, projAwayCoord, Away.val_mk, Localization.mk_pow, Localization.mk_mul]
          exact congrArg (Localization.mk _) (Subtype.ext (by
            simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow, pow_one, pow_add]))
      rw [val_mul, show (awayBase k n (X i) (r.coeff m)).val =
        Localization.mk (C (r.coeff m)) (1 : S) from rfl, hlp Finset.univ, Localization.mk_mul,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      have hfp : (m.prod fun j e => (X j : MvPolynomial _ k) ^ e) = ∏ j, X j ^ m j :=
        Finset.prod_subset (Finset.subset_univ _) fun _ _ h => by
          dsimp only; rw [Finsupp.notMem_support_iff.mp h, pow_zero]
      exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, hmd, monomial_eq, hfp]⟩
    have hvs (F : Finset (Fin (n + 1) →₀ ℕ)) (g : _ → A) :
        (∑ m ∈ F, g m).val = ∑ m ∈ F, (g m).val := by
      induction F using Finset.induction_on with
      | empty => exact val_zero
      | @insert _ _ h ih => rw [Finset.sum_insert h, Finset.sum_insert h, val_add, ih]
    have hls (F : Finset (Fin (n + 1) →₀ ℕ)) (f : _ → MvPolynomial (Fin (n + 1)) k) (s : S) :
        ∑ m ∈ F, Localization.mk (f m) s = Localization.mk (∑ m ∈ F, f m) s := by
      induction F using Finset.induction_on with
      | empty => simp [Localization.mk_zero]
      | @insert _ _ h ih =>
        rw [Finset.sum_insert h, Finset.sum_insert h, ih, Localization.add_mk_self]
    rw [map_sum, map_sum, hvs, Finset.sum_congr rfl hmon, hls, val_mk, ← as_sum r])
  refine Function.bijective_iff_has_inverse.mpr ⟨frA, hL, fun a => ?_⟩
  obtain ⟨m, r, hr, rfl⟩ := Away.mk_surjective G (polyX_mem_one k n i) a
  have hr' : r.IsHomogeneous m := show r ∈ G m by simpa only [smul_eq_mul, mul_one] using hr
  have hmk : Away.mk G (polyX_mem_one k n i) m r hr = mk ⟨m, ⟨r, hr'⟩, ⟨X i ^ m, hpX m⟩, hmP m⟩ :=
    val_injective _ (by simp only [Away.val_mk, val_mk])
  exact (congrArg (fun z => toA (frA z)) hmk).trans
    ((congrArg toA (hfmk m r hr' m _ _)).trans ((htH m r hr').trans hmk.symm))
private noncomputable def chartEquiv (k : Type u) [CommRing k] (n : ℕ) (i : Fin (n + 1)) :
    MvPolynomial {j : Fin (n + 1) // j ≠ i} k ≃+* Away (polyGrading k n) (X i) :=
  RingEquiv.ofBijective _ (chartToAway_bij k n i)
private noncomputable def projChartAwayι (k : Type u) [CommRing k] (n : ℕ) (i : Fin (n + 1)) :
    Spec (.of (Away (polyGrading k n) (X i))) ⟶ projectiveSpace k n :=
  Proj.awayι (polyGrading k n) (X i) (polyX_mem_one k n i) Nat.one_pos
private noncomputable def projChartPolyι (k : Type u) [CommRing k] (n : ℕ) (i : Fin (n + 1)) :
    Spec (.of (MvPolynomial {j : Fin (n + 1) // j ≠ i} k)) ⟶ projectiveSpace k n :=
  Spec.map (CommRingCat.ofHom (chartEquiv k n i).symm.toRingHom) ≫ projChartAwayι k n i
private instance isOpenImmersion_projChartAwayι (k : Type u) [CommRing k] (n : ℕ)
    (i : Fin (n + 1)) : IsOpenImmersion (projChartAwayι k n i) :=
  let U : (projectiveSpace k n).Opens := Proj.basicOpen (polyGrading k n) (X i)
  @IsOpenImmersion.comp _ _ _ _ U.ι (@IsOpenImmersion.of_isIso _ _ _ (Iso.isIso_inv _))
    inferInstance
private instance isOpenImmersion_projChartPolyι (k : Type u) [CommRing k] (n : ℕ)
    (i : Fin (n + 1)) : IsOpenImmersion (projChartPolyι k n i) :=
  have _ := specEquiv_isIso (chartEquiv k n i).symm
  @IsOpenImmersion.comp _ _ _ _ _ (IsOpenImmersion.of_isIso _) inferInstance
private theorem opensRange_projChartPolyι (k : Type u) [CommRing k] (n : ℕ) (i : Fin (n + 1)) :
    (projChartPolyι k n i).opensRange = projChart k n i := by
  have _ := specEquiv_isIso (chartEquiv k n i).symm
  exact (Scheme.Hom.opensRange_comp_of_isIso
    (Spec.map (CommRingCat.ofHom (chartEquiv k n i).symm.toRingHom)) (projChartAwayι k n i)).trans
    (Proj.opensRange_awayι (polyGrading k n) (X i) (polyX_mem_one k n i) Nat.one_pos)
private theorem isLocalizationElem_eq_projAwayCoord (k : Type u) [CommRing k] (n : ℕ)
    (l₁ l₂ : Fin (n + 1)) :
    Away.isLocalizationElem (polyX_mem_one k n l₁) (polyX_mem_one k n l₂) =
      projAwayCoord k n l₁ l₂ :=
  val_injective _ (by simp only [Away.isLocalizationElem, Away.val_mk, projAwayCoord, pow_one])
private theorem chartEquiv_X (k : Type u) [CommRing k] (n : ℕ) (i : Fin (n + 1))
    (j : {j : Fin (n + 1) // j ≠ i}) :
    chartEquiv k n i (X j) = projAwayCoord k n i j.1 := eval₂Hom_X' _ _ j
private theorem chartEquiv_C (k : Type u) [CommRing k] (n : ℕ) (i : Fin (n + 1)) (r : k) :
    chartEquiv k n i (C r) = awayBase k n (X i) r := eval₂Hom_C _ _ r
private theorem chartEquiv_symm (k : Type u) [CommRing k] (n : ℕ) (i j : Fin (n + 1)) (hj : j ≠ i) :
    (chartEquiv k n i).symm (projAwayCoord k n i j) = X ⟨j, hj⟩ :=
  (chartEquiv k n i).injective
    (((chartEquiv k n i).apply_symm_apply _).trans (chartEquiv_X k n i ⟨j, hj⟩).symm)
private theorem projChartPolyι_toSpec (k : Type u) [CommRing k] (n : ℕ) (i : Fin (n + 1)) :
    projChartPolyι k n i ≫ projectiveSpaceToSpec k n = Spec.map (CommRingCat.ofHom C) := by
  have h1 : projChartAwayι k n i ≫ projectiveSpaceToSpec k n =
      Spec.map (CommRingCat.ofHom (awayBase k n (X i))) := by
    refine (Category.assoc (projChartAwayι k n i)
      (Proj.toSpecZero (polyGrading k n)) _).symm.trans ?_
    change (Proj.awayι (polyGrading k n) (X i) (polyX_mem_one k n i) Nat.one_pos ≫
      Proj.toSpecZero (polyGrading k n)) ≫ _ = _
    rw [Proj.awayι_toSpecZero (polyGrading k n) (X i) (polyX_mem_one k n i) Nat.one_pos,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
  dsimp only [projChartPolyι]; rw [Category.assoc, h1, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun g => Spec.map (CommRingCat.ofHom g)) (RingHom.ext fun r =>
    (chartEquiv k n i).injective (by
      rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.apply_symm_apply]; exact (chartEquiv_C k n i r).symm))
private theorem isIntegral_of_open_domain_cover {X : Scheme.{u}} {ι : Type*} [Nonempty ι]
    (R : ι → Type u) [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    (f : ∀ i, Spec (.of (R i)) ⟶ X) [∀ i, IsOpenImmersion (f i)]
    (hcov : (⨆ i, (f i).opensRange) = ⊤)
    (hinter : ∀ i j : ι, (((f i).opensRange ⊓ (f j).opensRange : X.Opens) : Set X).Nonempty) :
    IsIntegral X := by
  have hd (i : ι) : IsIntegral (Spec (.of (R i))) := inferInstance
  have hir (i : ι) : IsIrreducible (((f i).opensRange : X.Opens) : Set X) := by
    have _ := hd i; simpa only [Scheme.Hom.coe_opensRange, Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ (Spec (.of (R i)))).image (f i)
        (f i).continuous.continuousOn
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have _ : IrreducibleSpace X :=
    { toPreirreducibleSpace := ⟨fun V₁ V₂ hV₁ hV₂ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ => by
        obtain ⟨i₁, hi₁⟩ := Opens.mem_iSup.mp
          (show x₁ ∈ ⨆ i, (f i).opensRange from hcov.symm ▸ Set.mem_univ x₁)
        obtain ⟨i₂, hi₂⟩ := Opens.mem_iSup.mp
          (show x₂ ∈ ⨆ i, (f i).opensRange from hcov.symm ▸ Set.mem_univ x₂)
        obtain ⟨y, hy₁, hy₂⟩ := hinter i₁ i₂
        obtain ⟨z₁, _, ⟨_, hz₁2⟩, hz₁V⟩ := (hir i₁).2 _ V₁
          ((f i₁).opensRange ⊓ (f i₂).opensRange).2 hV₁ ⟨y, hy₁, hy₁, hy₂⟩ ⟨x₁, hi₁, hx₁.2⟩
        obtain ⟨z₂, _, h1, h2⟩ := (hir i₂).2 V₁ V₂ hV₁ hV₂ ⟨z₁, hz₁2, hz₁V⟩ ⟨x₂, hi₂, hx₂.2⟩
        exact ⟨z₂, trivial, h1, h2⟩⟩
      toNonempty := let ⟨x, _⟩ := (hir i₀).1; ⟨x⟩ }
  have _ : IsReduced X := ⟨fun W => ⟨fun a ⟨m, hm⟩ => xRes_eq_of_cover
    (fun i => W ⊓ (f i).opensRange) (fun _ => inf_le_left) (xRes_infCov W _ hcov) fun i => by
      have _ := hd i
      have hi : f i ''ᵁ (f i ⁻¹ᵁ W) = W ⊓ (f i).opensRange :=
        (Scheme.Hom.image_preimage_eq_opensRange_inf _ _).trans (inf_comm _ _)
      have hn : IsNilpotent (((f i).appIso (f i ⁻¹ᵁ W)).hom
          (xRes ((le_of_eq hi).trans inf_le_left) a)) :=
        ⟨m, by rw [← map_pow, ← map_pow, hm, map_zero, map_zero]⟩
      have h0 := congrArg ((f i).appIso (f i ⁻¹ᵁ W)).inv hn.eq_zero
      rw [map_zero, cr_hi ((f i).appIso _)] at h0
      simpa only [map_zero, xRes_comp] using congrArg (xRes (le_of_eq hi.symm)) h0⟩⟩
  exact isIntegral_of_irreducibleSpace_of_isReduced X
private theorem isIntegral_projectiveSpace (k : Type u) [CommRing k] [IsDomain k] (n : ℕ) :
    IsIntegral (projectiveSpace k n) := by
  let _ : ∀ i, IsOpenImmersion (projChartPolyι k n i) := isOpenImmersion_projChartPolyι k n
  refine isIntegral_of_open_domain_cover (fun i : Fin (n + 1) => MvPolynomial {j // j ≠ i} k)
    (projChartPolyι k n) (by simp_rw [opensRange_projChartPolyι]; exact iSup_projChart k n)
    fun i j => ?_
  simp_rw [opensRange_projChartPolyι]
  exact ⟨⟨⊥, Ideal.isPrime_bot, fun h => X_ne_zero (0 : Fin (n + 1)) (h <|
    (HomogeneousIdeal.mem_irrelevant_iff _ _).mpr <|
      DirectSum.decompose_of_mem_ne (polyGrading k n) (polyX_mem_one k n 0) one_ne_zero)⟩,
    X_ne_zero i, X_ne_zero j⟩
private noncomputable def projRatioSec (k : Type u) [CommRing k] (n : ℕ) (num den : Fin (n + 1))
    {W : (projectiveSpace k n).Opens} (hW : W ≤ projChart k n den) : Γ(projectiveSpace k n, W) :=
  ⟨fun x => mk ⟨1, ⟨X num, polyX_mem_one k n num⟩, ⟨X den, polyX_mem_one k n den⟩,
    show X den ∉ x.1.asHomogeneousIdeal.toIdeal from hW x.2⟩,
   fun x => ⟨W, x.2, 𝟙 W, 1, ⟨X num, polyX_mem_one k n num⟩, ⟨X den, polyX_mem_one k n den⟩,
    fun y => show X den ∉ y.1.asHomogeneousIdeal.toIdeal from hW y.2, fun _ => rfl⟩⟩
private theorem projRatioSec_res (k : Type u) [CommRing k] (n : ℕ) (num den : Fin (n + 1))
    {W V : (projectiveSpace k n).Opens} (hW : W ≤ projChart k n den) (hVW : V ≤ W) :
    xRes hVW (projRatioSec k n num den hW) = projRatioSec k n num den (hVW.trans hW) := rfl
private theorem projRatioSec_self (k : Type u) [CommRing k] (n : ℕ) (i : Fin (n + 1))
    {W : (projectiveSpace k n).Opens} (hW : W ≤ projChart k n i) : projRatioSec k n i i hW = 1 :=
  sfext fun x => by
    let _ := x.1.isPrime; exact val_injective _ ((Localization.mk_self
      (⟨X i, show X i ∉ x.1.asHomogeneousIdeal.toIdeal from hW x.2⟩ : serreSubmonoid k n x.1)).trans
      (val_one (x := serreSubmonoid k n x.1)).symm)
private theorem projRatioSec_mul (k : Type u) [CommRing k] (n : ℕ) (a b c : Fin (n + 1))
    {W : (projectiveSpace k n).Opens} (hb : W ≤ projChart k n b) (hc : W ≤ projChart k n c) :
    projRatioSec k n a b hb * projRatioSec k n b c hc = projRatioSec k n a c hc :=
  sfext fun x => by
    let _ := x.1.isPrime; refine val_injective _ ?_
    let sb : serreSubmonoid k n x.1 := ⟨X b, show X b ∉ x.1.asHomogeneousIdeal.toIdeal from hb x.2⟩
    let sc : serreSubmonoid k n x.1 := ⟨X c, show X c ∉ x.1.asHomogeneousIdeal.toIdeal from hc x.2⟩
    change ((projRatioSec k n a b hb).1 x * (projRatioSec k n b c hc).1 x).val =
      Localization.mk (X a) sc
    rw [val_mul]; change Localization.mk (X a) sb * Localization.mk (X b) sc = _
    rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [sb, sc, Submonoid.coe_mul, OneMemClass.coe_one, one_mul]; ring⟩
private theorem projAwayToSection_coord (k : Type u) [CommRing k] (n : ℕ) (i j : Fin (n + 1)) :
    Proj.awayToSection (polyGrading k n) (X i) (projAwayCoord k n i j) =
      projRatioSec k n j i le_rfl := by
  refine sfext fun x => ?_; let _ := x.1.isPrime
  refine val_injective _ ((ProjectiveSpectrum.Proj.awayToSection_apply (polyGrading k n) (X i)
    (projAwayCoord k n i j) x).trans ?_)
  rw [show (projAwayCoord k n i j).val = Localization.mk (X j)
      (⟨X i, 1, pow_one _⟩ : Submonoid.powers (X i)) by simp [projAwayCoord, Away.mk, pow_one],
    Localization.mk_eq_mk', IsLocalization.map_mk', RingHom.id_apply, ← Localization.mk_eq_mk']; rfl
private noncomputable def serreCocycle (k : Type u) [CommRing k] (n : ℕ) :
    CocycleData (projectiveSpace k n) (ULift.{u} (Fin (n + 1))) where
  U i := projChart k n i.down
  cover := top_le_iff.mp fun x _ =>
    let ⟨i, hi⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ i, _ from (iSup_projChart k n).symm ▸ trivial)
    Opens.mem_iSup.mpr ⟨⟨i⟩, hi⟩
  g i j := ⟨projRatioSec k n j.down i.down inf_le_left, projRatioSec k n i.down j.down inf_le_right,
    (projRatioSec_mul k n _ _ _ _ _).trans (projRatioSec_self k n _ _),
    (projRatioSec_mul k n _ _ _ _ _).trans (projRatioSec_self k n _ _)⟩
  diag i := Units.ext (projRatioSec_self k n i.down inf_le_left)
  cocycle i j l := by
    change xRes _ (projRatioSec k n j.down i.down inf_le_left) *
      xRes _ (projRatioSec k n l.down j.down inf_le_left) =
      xRes _ (projRatioSec k n l.down i.down inf_le_left)
    rw [projRatioSec_res, projRatioSec_res, projRatioSec_res, mul_comm]
    exact projRatioSec_mul k n l.down j.down i.down _ _
private theorem sDivX_ex (k : Type u) [CommRing k] (n : ℕ) (W : (projectiveSpace k n).Opens)
    (s : serreTwistOneAddSubgroup k n W) (i : Fin (n + 1)) (x : ↑(W ⊓ projChart k n i)) :
    let _ := x.1.isPrime;
    ∃ q : AtPrime (polyGrading k n) x.1.asHomogeneousIdeal.toIdeal,
      q.val = s.1 ⟨x.1, x.2.1⟩ * Localization.mk 1 ⟨X i, x.2.2⟩ := by
  let _ := x.1.isPrime
  obtain ⟨V, hxV, _, d, r, t, ht, hr, htd, he⟩ := s.2 ⟨x.1, x.2.1⟩
  refine ⟨mk ⟨d + 1, ⟨r, hr⟩, ⟨t * X i, SetLike.mul_mem_graded htd (polyX_mem_one k n i)⟩,
    (serreSubmonoid k n x.1).mul_mem (ht ⟨x.1, hxV⟩) x.2.2⟩, ?_⟩
  rw [he ⟨x.1, hxV⟩, Localization.mk_mul, mul_one, val_mk]; rfl
private noncomputable def sDivX (k : Type u) [CommRing k] (n : ℕ)
    (W : (projectiveSpace k n).Opens) (s : serreTwistOneAddSubgroup k n W)
    (i : ULift.{u} (Fin (n + 1))) : Γ(projectiveSpace k n, W ⊓ (serreCocycle k n).U i) :=
  ⟨fun x => (sDivX_ex k n W s i.down x).choose, fun x => by
    obtain ⟨V, hxV, _, d, r, t, ht, hr, htd, he⟩ := s.2 ⟨x.1, x.2.1⟩
    refine ⟨(W ⊓ (serreCocycle k n).U i) ⊓ V, ⟨x.2, hxV⟩, homOfLE inf_le_left, d + 1, ⟨r, hr⟩,
      ⟨t * X i.down, SetLike.mul_mem_graded htd (polyX_mem_one k n i.down)⟩,
      fun y => (serreSubmonoid k n y.1).mul_mem (ht ⟨y.1, y.2.2⟩) y.2.1.2, fun y => ?_⟩
    let _ := y.1.isPrime; apply val_injective
    rw [(sDivX_ex k n W s i.down ⟨y.1, y.2.1⟩).choose_spec, he ⟨y.1, y.2.2⟩,
      Localization.mk_mul, mul_one, val_mk]; rfl⟩
private noncomputable def sPreHom (k : Type u) [CommRing k] (n : ℕ) :
    serreTwistOnePresheaf k n ⟶ (serreCocycle k n).sheaf.val :=
  let P := projectiveSpace k n; let sc := serreCocycle k n; let dX := sDivX k n
  have hdV (W : P.Opens) (s : serreTwistOneAddSubgroup k n W) (i : ULift.{u} (Fin (n + 1)))
      (x : ↑(W ⊓ sc.U i)) : let _ := x.1.isPrime;
      ((dX W s i).1 x).val = s.1 ⟨x.1, x.2.1⟩ * Localization.mk 1 ⟨X i.down, x.2.2⟩ :=
    (sDivX_ex k n W s i.down x).choose_spec
  PresheafOfModules.homMk
    { app := fun W => AddCommGrpCat.ofHom
        { toFun := fun (s : serreTwistOneAddSubgroup k n W.unop) =>
            (⟨dX W.unop s, fun i j => sfext fun x => by
              let _ := x.1.isPrime
              refine val_injective _ ((hdV W.unop s i ⟨x.1, x.2.1, x.2.2.1⟩).trans ?_)
              let si : serreSubmonoid k n x.1 := ⟨X i.down, x.2.2.1⟩
              let sj : serreSubmonoid k n x.1 := ⟨X j.down, x.2.2.2⟩
              have hc : Localization.mk (X j.down) si * Localization.mk 1 sj =
                  Localization.mk 1 si := by
                rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
                exact ⟨1, by
                  simp only [si, sj, Submonoid.coe_mul, OneMemClass.coe_one, one_mul]; ring⟩
              change _ = ((projRatioSec k n j.down i.down inf_le_left).1 ⟨x.1, x.2.2⟩ *
                (dX W.unop s j).1 ⟨x.1, x.2.1, x.2.2.2⟩).val
              refine Eq.trans ?_ (val_mul _ _).symm
              refine Eq.trans ?_ (congrArg₂ (· * ·)
                (show Localization.mk (X j.down) si =
                  ((projRatioSec k n j.down i.down inf_le_left).1 ⟨x.1, x.2.2⟩).val from rfl)
                (hdV W.unop s j ⟨x.1, x.2.1, x.2.2.2⟩).symm)
              rw [← hc]; ring⟩ : sc.secSubgroup W.unop)
          map_zero' := sfext fun i => sfext fun x => by
            let _ := x.1.isPrime
            exact val_injective _ ((hdV W.unop 0 i x).trans ((zero_mul _).trans val_zero.symm))
          map_add' := fun s₁ s₂ => sfext fun i => sfext fun x => by
            let _ := x.1.isPrime; refine val_injective _ ((hdV W.unop (s₁ + s₂) i x).trans ?_)
            change _ = ((dX W.unop s₁ i).1 x + (dX W.unop s₂ i).1 x).val; rw [val_add]
            exact (add_mul (s₁.1 _) (s₂.1 _) _).trans
              (congrArg₂ (· + ·) (hdV W.unop s₁ i x).symm (hdV W.unop s₂ i x).symm) }
      naturality := fun {W V} f => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s =>
        sfext fun i => sfext fun x => by
          let _ := x.1.isPrime; exact val_injective _
            ((hdV W.unop s i ⟨x.1, leOfHom f.unop x.2.1, x.2.2⟩).trans
              (hdV V.unop ⟨fun y => s.1 ⟨y.1, leOfHom f.unop y.2⟩,
                ((serreTwistOnePresheaf k n).presheaf.map f s).2⟩ i x).symm)) }
    fun W r s => sfext fun i => sfext fun x => by
      let _ := x.1.isPrime
      let s₀ : serreTwistOneAddSubgroup k n W.unop := s
      let r₀ : Γ(P, W.unop) := r
      let rs : serreTwistOneAddSubgroup k n W.unop := r • s
      refine val_injective _ ((hdV W.unop rs i x).trans ?_)
      change (r₀.1 ⟨x.1, x.2.1⟩).val * s₀.1 ⟨x.1, x.2.1⟩ * _ =
        (r₀.1 ⟨x.1, x.2.1⟩ * (dX W.unop s₀ i).1 x).val
      rw [val_mul]; exact (mul_assoc _ _ _).trans (congrArg _ (hdV W.unop s₀ i x).symm)
private noncomputable def serreTwistOneIso (k : Type u) [CommRing k] (n : ℕ) :
    serreTwistOne k n ≅ (serreCocycle k n).sheaf := by
  let P := projectiveSpace k n; let sc := serreCocycle k n; let φ₀ := sPreHom k n
  have hφ (W : P.Opens) (s : serreTwistOneAddSubgroup k n W) (i : ULift.{u} (Fin (n + 1)))
      (x : ↑(W ⊓ sc.U i)) : let _ := x.1.isPrime;
      (((show sc.secSubgroup W from φ₀.app (op W) s).1 i).1 x).val =
        s.1 ⟨x.1, x.2.1⟩ * Localization.mk 1 ⟨X i.down, x.2.2⟩ :=
    (sDivX_ex k n W s i.down x).choose_spec
  clear_value φ₀
  refine sheafifyIso (serreTwistOnePresheaf k n) sc.sheaf φ₀ sc.U sc.cover fun i₀ W hW =>
    ⟨fun s₁ s₂ he => sfext fun x => ?_, fun t => ?_⟩
  · let _ := x.1.isPrime
    let xi : ↑(W ⊓ sc.U i₀) :=
      ⟨x.1, x.2, show X i₀.down ∉ x.1.asHomogeneousIdeal.toIdeal from hW x.2⟩
    let si : serreSubmonoid k n x.1 := ⟨X i₀.down, xi.2.2⟩
    have hi := congrFun (congrArg Subtype.val (show (φ₀.app (op W) s₁ : sc.secSubgroup W) =
      φ₀.app (op W) s₂ from he)) i₀
    have hx : s₁.1 x * Localization.mk 1 si = s₂.1 x * Localization.mk 1 si :=
      (hφ W s₁ i₀ xi).symm.trans ((congrArg val (congrFun (congrArg Subtype.val hi) xi)).trans
        (hφ W s₂ i₀ xi))
    have hm : Localization.mk (1 : MvPolynomial _ k) si * Localization.mk (X i₀.down) 1 = 1 := by
      rw [Localization.mk_mul, one_mul, mul_one]; exact Localization.mk_self si
    rw [← mul_one (s₁.1 x), ← hm, ← mul_assoc, hx, mul_assoc, hm, mul_one]
  · let _ := sc.secModule W; let t₀ : sc.secSubgroup W := t
    let r : Γ(P, W) := xRes (le_inf le_rfl hW) (t₀.1 i₀)
    have hr : r = sc.trivLinearEquiv i₀ hW t₀ := rfl; clear_value r
    let s : serreTwistOneAddSubgroup k n W :=
      ⟨fun x => let _ := x.1.isPrime; (r.1 x).val * Localization.mk (X i₀.down) 1, fun x => by
        obtain ⟨V, hxV, hVW, d, nm, dn, hdn, he⟩ := r.2 x
        refine ⟨V, hxV, leOfHom hVW, d, nm.1 * X i₀.down, dn.1, hdn,
          SetLike.mul_mem_graded nm.2 (polyX_mem_one k n i₀.down), dn.2, fun y => ?_⟩
        let _ := y.1.isPrime
        change (r.1 ⟨y.1, leOfHom hVW y.2⟩).val * Localization.mk (X i₀.down) 1 = _
        have hy : (r.1 ⟨y.1, leOfHom hVW y.2⟩).val = Localization.mk nm.1 ⟨dn.1, hdn y⟩ :=
          (congrArg val (he y)).trans (val_mk _)
        rw [hy, Localization.mk_mul, mul_one]⟩
    refine ⟨s, (sc.trivLinearEquiv i₀ hW).injective
      ((sfext fun x => ?_).trans hr)⟩
    let _ := x.1.isPrime
    let xi : ↑(W ⊓ sc.U i₀) :=
      ⟨x.1, x.2, show X i₀.down ∉ x.1.asHomogeneousIdeal.toIdeal from hW x.2⟩
    let si : serreSubmonoid k n x.1 := ⟨X i₀.down, xi.2.2⟩
    refine val_injective _ ((hφ W s i₀ xi).trans ?_)
    change (r.1 x).val * Localization.mk (X i₀.down) 1 * Localization.mk 1 si = _
    have hms : Localization.mk (X i₀.down) (1 : serreSubmonoid k n x.1) *
        Localization.mk 1 si = 1 := by
      rw [Localization.mk_mul, mul_one, one_mul]; exact Localization.mk_self si
    rw [mul_assoc, hms, mul_one]
end S1cB

/-- The Serre twisting sheaf `O(1)` on `P^n_k` is invertible over every commutative ring `k`. -/
theorem isInvertibleSheaf_serreTwistOne (k : Type u) [CommRing k] (n : ℕ) :
    IsInvertibleSheaf (serreTwistOne k n) :=
  isInvertibleSheaf_of_iso (serreTwistOneIso k n).symm (serreCocycle k n).isInvertibleSheaf

open AlgebraicGeometry CategoryTheory in
/-- Every very ample `O_X`-module is invertible. -/
theorem isInvertibleSheaf_of_isVeryAmpleOver {k : Type u} [CommRing k] {X : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {L : X.Modules} (hL : IsVeryAmpleOver k p L) : IsInvertibleSheaf L :=
  let ⟨n, ι, _, _, ⟨e⟩⟩ := hL
  isInvertibleSheaf_of_iso (((Scheme.Modules.pullback ι).mapIso (serreTwistOneIso k n) ≪≫
    (serreCocycle k n).pullbackIso ι).symm ≪≫ e) ((serreCocycle k n).pullback ι).isInvertibleSheaf

open AlgebraicGeometry CategoryTheory in
private theorem isVeryAmpleOver_of_iso {k : Type u} [CommRing k] {X : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {L M : X.Modules} (e : L ≅ M) (hL : IsVeryAmpleOver k p L) :
    IsVeryAmpleOver k p M :=
  let ⟨n, ι, hp, hcl, ⟨eι⟩⟩ := hL; ⟨n, ι, hp, hcl, ⟨eι ≪≫ e⟩⟩

open AlgebraicGeometry CategoryTheory in
/-- The Serre twisting sheaf `O(1)` is very ample over `k` (via the identity closed immersion on
`P^n_k`). -/
theorem isVeryAmpleOver_serreTwistOne (k : Type u) [CommRing k] (n : ℕ) :
    IsVeryAmpleOver k (projectiveSpaceToSpec k n) (serreTwistOne k n) :=
  ⟨n, 𝟙 (projectiveSpace k n), Category.id_comp _, inferInstance,
    ⟨(Scheme.Modules.pullbackId (projectiveSpace k n)).app (serreTwistOne k n)⟩⟩

/-- The Serre twisting sheaf `O(1)` is ample over `k`. -/
theorem isAmpleOver_serreTwistOne (k : Type u) [CommRing k] (n : ℕ) :
    IsAmpleOver k (projectiveSpaceToSpec k n) (serreTwistOne k n) :=
  ⟨isInvertibleSheaf_serreTwistOne k n, 1, Nat.one_pos,
    isVeryAmpleOver_of_iso (tensorPowerOneIso (isInvertibleSheaf_serreTwistOne k n)).symm
      (isVeryAmpleOver_serreTwistOne k n)⟩

open AlgebraicGeometry CategoryTheory TopologicalSpace in
/-- Every very ample `O_X`-module is finitely globally generated (pulled back from the standard
coordinate sections `X_0, ..., X_n` of `O(1)` on `P^n_k`). -/
theorem isFinitelyGloballyGenerated_of_isVeryAmpleOver {k : Type u} [CommRing k] {X : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {L : X.Modules} (hL : IsVeryAmpleOver k p L) :
    IsFinitelyGloballyGenerated L := by
  obtain ⟨n, ι, _, _, ⟨e⟩⟩ := hL; let C := (serreCocycle k n).pullback ι
  refine isFinitelyGloballyGenerated_of_iso
    (((Scheme.Modules.pullback ι).mapIso (serreTwistOneIso k n) ≪≫
      (serreCocycle k n).pullbackIso ι).symm ≪≫ e)
    (C.isFinitelyGloballyGenerated_iff.mpr ⟨n + 1,
      fun l i => ι.app (projChart k n i.down) (projRatioSec k n l i.down le_rfl),
      fun l i j => ?_, fun i x hxi => ?_⟩)
  · refine (app_xRes ι (inf_le_left : projChart k n i.down ⊓ projChart k n j.down ≤ _) _).trans
      (Eq.trans ?_ (congrArg ((C.g i j).val * ·)
        (app_xRes ι (inf_le_right : projChart k n i.down ⊓ projChart k n j.down ≤ _) _).symm))
    refine Eq.trans ?_ (map_mul (ι.app (projChart k n i.down ⊓ projChart k n j.down)).hom
      (projRatioSec k n j.down i.down inf_le_left)
      (xRes inf_le_right (projRatioSec k n l j.down le_rfl)))
    rw [projRatioSec_res, projRatioSec_res, mul_comm, projRatioSec_mul]
  · obtain ⟨l, hxl⟩ := Opens.mem_iSup.mp (show ι x ∈ ⨆ l, projChart k n l from
      (iSup_projChart k n).symm ▸ Set.mem_univ (ι x))
    refine ⟨l, ?_⟩
    change x ∈ X.basicOpen (ι.app (projChart k n i.down) (projRatioSec k n l i.down le_rfl))
    rw [← Scheme.preimage_basicOpen ι (projRatioSec k n l i.down le_rfl)]
    change ι x ∈ (projectiveSpace k n).basicOpen _
    have hm : ι x ∈ (projectiveSpace k n).toRingedSpace.basicOpen
        (xRes (inf_le_right : projChart k n l ⊓ projChart k n i.down ≤ _)
          (projRatioSec k n l i.down le_rfl)) := by
      rw [RingedSpace.basicOpen_of_isUnit _ ⟨⟨projRatioSec k n l i.down inf_le_right,
        projRatioSec k n i.down l inf_le_left,
        (projRatioSec_mul k n _ _ _ _ _).trans (projRatioSec_self k n _ _),
        (projRatioSec_mul k n _ _ _ _ _).trans (projRatioSec_self k n _ _)⟩,
        (projRatioSec_res k n l i.down le_rfl inf_le_right).symm⟩]; exact ⟨hxl, hxi⟩
    change ι x ∈ (projectiveSpace k n).basicOpen _ at hm
    rw [xRes_apply, Scheme.basicOpen_res] at hm; exact hm.2

section S1cC
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace HomogeneousLocalization
  Scheme.Modules
private noncomputable def cocycleSecOpen {X : Scheme.{u}} {ι : Type u} (C : CocycleData X ι)
    (sl : ∀ i : ι, Γ(X, C.U i)) : X.Opens := ⨆ i : ι, X.basicOpen (sl i)
private theorem secOpen_inf {X : Scheme.{u}} {ι : Type u} (C : CocycleData X ι)
    (sl : ∀ i, Γ(X, C.U i)) (hsl : C.GSec sl) (i : ι) :
    cocycleSecOpen C sl ⊓ C.U i = X.basicOpen (sl i) := by
  ext x; refine ⟨fun ⟨h1, hxi⟩ => ?_, fun h => ⟨Opens.mem_iSup.mpr ⟨i, h⟩, X.basicOpen_le _ h⟩⟩
  obtain ⟨j, hxj⟩ := Opens.mem_iSup.mp h1; have hxjU := X.basicOpen_le (sl j) hxj
  have hm : x ∈ X.basicOpen (xRes (inf_le_left : C.U i ⊓ C.U j ≤ C.U i) (sl i)) := by
    rw [hsl i j, Scheme.basicOpen_mul]
    refine ⟨?_, by rw [xRes_apply, Scheme.basicOpen_res]; exact ⟨⟨hxi, hxjU⟩, hxj⟩⟩
    change x ∈ X.toRingedSpace.basicOpen (C.g i j).val
    rw [RingedSpace.basicOpen_of_isUnit _ (C.g i j).isUnit]; exact ⟨hxi, hxjU⟩
  rw [xRes_apply, Scheme.basicOpen_res] at hm; exact hm.2
private noncomputable def cocycleSecInvUnit {X : Scheme.{u}} {ι : Type u} (C : CocycleData X ι)
    (sl : ∀ i : ι, Γ(X, C.U i))
    (hsl : ∀ i j, xRes inf_le_left (sl i) = (C.g i j).val * xRes inf_le_right (sl j)) (i : ι) :
    Γ(X, cocycleSecOpen C sl ⊓ C.U i)ˣ :=
  (show IsUnit (xRes (inf_le_right : cocycleSecOpen C sl ⊓ C.U i ≤ C.U i) (sl i)) by
    rw [show xRes (inf_le_right : cocycleSecOpen C sl ⊓ C.U i ≤ C.U i) (sl i) =
      xRes (le_of_eq (secOpen_inf C sl hsl i)) (xRes (X.basicOpen_le (sl i)) (sl i)) from
      (xRes_comp _ _ _).symm]
    exact (RingedSpace.isUnit_res_basicOpen X.toRingedSpace (sl i)).map _).unit
private theorem secRatio_ex {X : Scheme.{u}} {ι : Type u} (C : CocycleData X ι)
    (sl sm : ∀ i, Γ(X, C.U i)) (hsl : C.GSec sl) (hsm : C.GSec sm) :
    ∃ s : Γ(X, cocycleSecOpen C sl), ∀ i : ι,
      xRes (inf_le_left : cocycleSecOpen C sl ⊓ C.U i ≤ _) s =
        xRes inf_le_right (sm i) * (cocycleSecInvUnit C sl hsl i).inv :=
  (xRes_glue _ (fun _ => inf_le_left) (xRes_infCov _ C.U C.cover)
    (fun i => xRes inf_le_right (sm i) * (cocycleSecInvUnit C sl hsl i).inv) fun i j => by
      let W := cocycleSecOpen C sl; let V : X.Opens := (W ⊓ C.U i) ⊓ (W ⊓ C.U j)
      have htr (t : ∀ i, Γ(X, C.U i)) (ht : C.GSec t) :
          xRes (inf_le_left : V ≤ W ⊓ C.U i) (xRes inf_le_right (t i)) =
            xRes (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
              (C.g i j).val * xRes (inf_le_right : V ≤ W ⊓ C.U j) (xRes inf_le_right (t j)) := by
        simp only [xRes_comp]; simpa only [map_mul, xRes_comp] using congrArg
          (xRes (inf_le_inf inf_le_right inf_le_right : V ≤ C.U i ⊓ C.U j)) (ht i j)
      let ui := cocycleSecInvUnit C sl hsl i; let uj := cocycleSecInvUnit C sl hsl j
      simp only [map_mul]; rw [← unit_can (xRes (inf_le_right : V ≤ W ⊓ C.U j)) uj (_ * _)]
      change _ * xRes inf_le_right (xRes inf_le_right (sl j)) * _ = _
      have rr (a b c d e : Γ(X, V)) : a * b * c * d * e = b * e * (a * d) * c := by ring
      rw [htr sm hsm, rr, ← htr sl hsl]
      exact unit_can (xRes (inf_le_left : V ≤ W ⊓ C.U i)) ui _).exists
private noncomputable def cocycleSecRatio {X : Scheme.{u}} {ι : Type u} (C : CocycleData X ι)
    (sl sm : ∀ i : ι, Γ(X, C.U i))
    (hsl : ∀ i j, xRes inf_le_left (sl i) = (C.g i j).val * xRes inf_le_right (sl j))
    (hsm : ∀ i j, xRes inf_le_left (sm i) = (C.g i j).val * xRes inf_le_right (sm j)) :
    Γ(X, cocycleSecOpen C sl) := (secRatio_ex C sl sm hsl hsm).choose
private theorem cocycleSecRatio_spec {X : Scheme.{u}} {ι : Type u} (C : CocycleData X ι)
    (sl sm : ∀ i : ι, Γ(X, C.U i))
    (hsl : ∀ i j, xRes inf_le_left (sl i) = (C.g i j).val * xRes inf_le_right (sl j))
    (hsm : ∀ i j, xRes inf_le_left (sm i) = (C.g i j).val * xRes inf_le_right (sm j)) (i : ι) :
    xRes (inf_le_left : cocycleSecOpen C sl ⊓ C.U i ≤ cocycleSecOpen C sl)
        (cocycleSecRatio C sl sm hsl hsm) =
      xRes inf_le_right (sm i) * (cocycleSecInvUnit C sl hsl i).inv :=
  (secRatio_ex C sl sm hsl hsm).choose_spec i
private theorem secRatio_self {X : Scheme.{u}} {ι : Type u} (C : CocycleData X ι)
    (sl : ∀ i, Γ(X, C.U i)) (hsl : C.GSec sl) : cocycleSecRatio C sl sl hsl hsl = 1 :=
  C.eq_inf fun i => by
    rw [cocycleSecRatio_spec C sl sl hsl hsl i, map_one]
    exact (cocycleSecInvUnit C sl hsl i).val_inv
private theorem secRatio_mul {X : Scheme.{u}} {ι : Type u} (C : CocycleData X ι)
    (sa sb sc : ∀ i, Γ(X, C.U i)) (hsa : C.GSec sa) (hsb : C.GSec sb) (hsc : C.GSec sc) :
    xRes (inf_le_left : cocycleSecOpen C sa ⊓ cocycleSecOpen C sb ≤ _)
        (cocycleSecRatio C sa sb hsa hsb) *
      xRes inf_le_right (cocycleSecRatio C sb sc hsb hsc) =
    xRes inf_le_left (cocycleSecRatio C sa sc hsa hsc) :=
  C.eq_inf fun i => by
    let W := cocycleSecOpen C sa ⊓ cocycleSecOpen C sb
    have ea := congrArg (xRes (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
      W ⊓ C.U i ≤ _)) (cocycleSecRatio_spec C sa sb hsa hsb i)
    have eb := congrArg (xRes (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
      W ⊓ C.U i ≤ _)) (cocycleSecRatio_spec C sb sc hsb hsc i)
    have ec := congrArg (xRes (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
      W ⊓ C.U i ≤ _)) (cocycleSecRatio_spec C sa sc hsa hsc i)
    have hv := congrArg (xRes (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
      W ⊓ C.U i ≤ _)) (cocycleSecInvUnit C sb hsb i).val_inv
    change xRes _ (xRes _ (sb i) * (cocycleSecInvUnit C sb hsb i).inv) = xRes _ 1 at hv
    simp only [map_mul, map_one, xRes_comp] at ea eb ec hv ⊢
    have rr (a b c d : Γ(X, W ⊓ C.U i)) : a * b * (c * d) = c * b * (a * d) := by ring
    rw [ea, eb, ec, rr, hv, mul_one]
private noncomputable def cocycleChartRingHom (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) {ι : Type u} (C : CocycleData X ι) {n : ℕ}
    (s : Fin (n + 1) → ∀ i : ι, Γ(X, C.U i))
    (hs : ∀ l i j, xRes inf_le_left (s l i) = (C.g i j).val * xRes inf_le_right (s l j))
    (l : Fin (n + 1)) :
    MvPolynomial {m : Fin (n + 1) // m ≠ l} k →+* Γ(X, cocycleSecOpen C (s l)) :=
  MvPolynomial.eval₂Hom ((xRes (le_top : cocycleSecOpen C (s l) ≤ ⊤)).comp
    ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom)
    fun m => cocycleSecRatio C (s l) (s m.1) (hs l) (hs m.1)
private theorem cocycleChartRingHom_X (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) {ι : Type u} (C : CocycleData X ι) {n : ℕ}
    (s : Fin (n + 1) → ∀ i : ι, Γ(X, C.U i))
    (hs : ∀ l i j, xRes inf_le_left (s l i) = (C.g i j).val * xRes inf_le_right (s l j))
    (m : Fin (n + 1)) (j : {j : Fin (n + 1) // j ≠ m}) :
    cocycleChartRingHom k p C s hs m (MvPolynomial.X j) =
      cocycleSecRatio C (s m) (s j.1) (hs m) (hs j.1) := MvPolynomial.eval₂Hom_X' _ _ j
private noncomputable def chartMor (k : Type u) [CommRing k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    {ι : Type u} (C : CocycleData X ι) {n : ℕ} (s : Fin (n + 1) → ∀ i, Γ(X, C.U i))
    (hs : ∀ l, C.GSec (s l)) (l : Fin (n + 1)) :
    (cocycleSecOpen C (s l)).toScheme ⟶ Spec (.of (MvPolynomial {m : Fin (n + 1) // m ≠ l} k)) :=
  (cocycleSecOpen C (s l)).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (cocycleChartRingHom k p C s hs l))
private theorem chartMor_glue (k : Type u) [CommRing k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    {ι : Type u} (C : CocycleData X ι) {n : ℕ} (s : Fin (n + 1) → ∀ i, Γ(X, C.U i))
    (hs : ∀ l, C.GSec (s l)) (l₁ l₂ : Fin (n + 1)) :
    X.homOfLE (inf_le_left : cocycleSecOpen C (s l₁) ⊓ cocycleSecOpen C (s l₂) ≤ _) ≫
      chartMor k p C s hs l₁ ≫ projChartPolyι k n l₁ =
    X.homOfLE inf_le_right ≫ chartMor k p C s hs l₂ ≫ projChartPolyι k n l₂ := by
  let G := polyGrading k n; let hX := polyX_mem_one k n
  let W (l : Fin (n + 1)) := cocycleSecOpen C (s l); let W₁₂ := W l₁ ⊓ W l₂
  let ρf (l : Fin (n + 1)) (hl : W₁₂ ≤ W l) : Away G (MvPolynomial.X l) →+* Γ(X, W₁₂) :=
    (xRes hl).comp ((cocycleChartRingHom k p C s hs l).comp (chartEquiv k n l).symm.toRingHom)
  have hρc (l j : Fin (n + 1)) (hl : W₁₂ ≤ W l) :
      ρf l hl (projAwayCoord k n l j) = xRes hl (cocycleSecRatio C (s l) (s j) (hs l) (hs j)) := by
    by_cases hj : j = l
    · subst hj; rw [coord_self, map_one, secRatio_self, map_one]
    · exact congrArg (xRes hl) ((congrArg (cocycleChartRingHom k p C s hs l)
        (chartEquiv_symm k n l j hj)).trans (cocycleChartRingHom_X k p C s hs l ⟨j, hj⟩))
  have hm12 : xRes inf_le_left (cocycleSecRatio C (s l₁) (s l₂) (hs l₁) (hs l₂)) *
      xRes inf_le_right (cocycleSecRatio C (s l₂) (s l₁) (hs l₂) (hs l₁)) = 1 :=
    (secRatio_mul C _ _ _ (hs l₁) (hs l₂) (hs l₁)).trans (by rw [secRatio_self, map_one])
  have hu12 : IsUnit (ρf l₁ inf_le_left (projAwayCoord k n l₁ l₂)) :=
    ⟨⟨_, _, hm12, (mul_comm _ _).trans hm12⟩, (hρc l₁ l₂ inf_le_left).symm⟩
  let A₁₂ := Away G (MvPolynomial.X l₁ * MvPolynomial.X l₂)
  let am1 : Away G (MvPolynomial.X l₁) →+* A₁₂ := awayMap G (hX l₂) rfl
  let am2 : Away G (MvPolynomial.X l₂) →+* A₁₂ := awayMap G (hX l₁) (mul_comm _ _)
  let _ : Algebra (Away G (MvPolynomial.X l₁)) A₁₂ := am1.toAlgebra
  have _ : IsLocalization.Away (projAwayCoord k n l₁ l₂) A₁₂ := by
    rw [← isLocalizationElem_eq_projAwayCoord k n l₁ l₂]
    exact Away.isLocalization_mul (𝒜 := G) (hX l₁) (hX l₂) rfl Nat.one_ne_zero
  let ρ₁₂ : A₁₂ →+* Γ(X, W₁₂) := IsLocalization.Away.lift (S := A₁₂) (projAwayCoord k n l₁ l₂) hu12
  have hf1 : ρ₁₂.comp am1 = ρf l₁ inf_le_left := IsLocalization.Away.lift_comp _ hu12
  have hf2 : ρ₁₂.comp am2 = ρf l₂ inf_le_right := by
    have he : (ρ₁₂.comp am2).comp (chartEquiv k n l₂).toRingHom =
        (ρf l₂ inf_le_right).comp (chartEquiv k n l₂).toRingHom :=
      MvPolynomial.ringHom_ext (fun r => by
        have hcr (l : Fin (n + 1)) := chartEquiv_C k n l r
        have hsr (l : Fin (n + 1)) :
            (chartEquiv k n l).symm (awayBase k n (MvPolynomial.X l) r) = MvPolynomial.C r :=
          (chartEquiv k n l).injective (by simp [hcr])
        have hb : am2 (awayBase k n (MvPolynomial.X l₂) r) =
            am1 (awayBase k n (MvPolynomial.X l₁) r) := by
          dsimp only [am1, am2, awayBase, RingHom.comp_apply]
          rw [awayMap_fromZeroRingHom, awayMap_fromZeroRingHom]
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hcr, hb]
        have ha1 (z : _) : ρ₁₂ (am1 z) = ρf l₁ inf_le_left z := RingHom.congr_fun hf1 z
        rw [ha1]
        simp only [ρf, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          hsr, cocycleChartRingHom, MvPolynomial.eval₂Hom_C, xRes_comp])
        fun (j : {j : Fin (n + 1) // j ≠ l₂}) => by
        have hm := congrArg ρ₁₂ (val_injective _ (by
          dsimp only [am1, am2, projAwayCoord]
          rw [val_mul, awayMap_mk, awayMap_mk, awayMap_mk, Away.val_mk, Away.val_mk, Away.val_mk,
            Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]; ring⟩) :
          am1 (projAwayCoord k n l₁ l₂) * am2 (projAwayCoord k n l₂ j.1) =
            am1 (projAwayCoord k n l₁ j.1))
        have ha1 (z : _) : ρ₁₂ (am1 z) = ρf l₁ inf_le_left z := RingHom.congr_fun hf1 z
        rw [map_mul, ha1, ha1, hρc l₁ j.1 inf_le_left] at hm
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          chartEquiv_X k n l₂ j]
        exact hu12.mul_left_cancel (hm.trans (by
          rw [hρc l₁ l₂ inf_le_left, hρc l₂ j.1 inf_le_right]
          exact (secRatio_mul C _ _ _ (hs l₁) (hs l₂) (hs j.1)).symm))
    ext a; simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      (chartEquiv k n l₂).apply_symm_apply] using RingHom.congr_fun he ((chartEquiv k n l₂).symm a)
  let ι₁₂ := Proj.awayι G (MvPolynomial.X l₁ * MvPolynomial.X l₂)
    (SetLike.mul_mem_graded (hX l₁) (hX l₂)) (by omega)
  have hsd (l l' : Fin (n + 1)) (hl : W₁₂ ≤ W l)
      (hm : MvPolynomial.X l₁ * MvPolynomial.X l₂ = MvPolynomial.X l * MvPolynomial.X l')
      (hf : ρ₁₂.comp (awayMap G (hX l') hm) = ρf l hl) :
      X.homOfLE hl ≫ (chartMor k p C s hs l ≫ projChartPolyι k n l) =
        W₁₂.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρ₁₂) ≫ ι₁₂ := by
    dsimp only [chartMor, projChartPolyι, projChartAwayι]; simp only [Category.assoc]
    rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc, show Spec.map (CommRingCat.ofHom ρ₁₂) ≫
        ι₁₂ = Spec.map (CommRingCat.ofHom (ρf l hl)) ≫ Proj.awayι G _ (hX l) Nat.one_pos by
      rw [show ι₁₂ = _ from (Proj.SpecMap_awayMap_awayι G (hX l) Nat.one_pos (hX l') hm).symm]
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hf]]; congr 1
    have hsc : Spec.map (X.presheaf.map (homOfLE hl).op) ≫
        Spec.map (CommRingCat.ofHom (cocycleChartRingHom k p C s hs l)) ≫
        Spec.map (CommRingCat.ofHom (chartEquiv k n l).symm.toRingHom) =
        Spec.map (CommRingCat.ofHom (ρf l hl)) := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => by
        simp [ρf, xRes, RingHom.comp_apply]))
    simp only [← Category.assoc] at hsc ⊢
    exact congrArg (· ≫ Proj.awayι G _ (hX l) Nat.one_pos) hsc
  exact (hsd l₁ l₂ inf_le_left rfl hf1).trans (hsd l₂ l₁ inf_le_right (mul_comm _ _) hf2).symm
private theorem secOpen_iSup {X : Scheme.{u}} {ι : Type u} (C : CocycleData X ι) {n : ℕ}
    (s : Fin (n + 1) → ∀ i, Γ(X, C.U i)) (hc : C.GCov s) : (⨆ l, cocycleSecOpen C (s l)) = ⊤ :=
  top_le_iff.mp fun x _ => let ⟨i, hxi⟩ := C.mem_cov x; let ⟨l, hxl⟩ := hc i x hxi;
    Opens.mem_iSup.mpr ⟨l, Opens.mem_iSup.mpr ⟨i, hxl⟩⟩
private theorem chartMor_pb_glue (k : Type u) [CommRing k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    {ι : Type u} (C : CocycleData X ι) {n : ℕ} (s : Fin (n + 1) → ∀ i, Γ(X, C.U i))
    (hs : ∀ l, C.GSec (s l)) (hc : C.GCov s) (l₁ l₂ : Fin (n + 1)) :
    let cov := X.openCoverOfIsOpenCover (fun l => cocycleSecOpen C (s l)) (secOpen_iSup C s hc)
    Limits.pullback.fst (cov.f l₁) (cov.f l₂) ≫ (chartMor k p C s hs l₁ ≫ projChartPolyι k n l₁) =
      Limits.pullback.snd (cov.f l₁) (cov.f l₂) ≫
        (chartMor k p C s hs l₂ ≫ projChartPolyι k n l₂) := by
  intro cov; let W (l : Fin (n + 1)) := cocycleSecOpen C (s l); let W₁₂ := W l₁ ⊓ W l₂
  let g₁₂ := Limits.pullback.fst (W l₁).ι (W l₂).ι ≫ (W l₁).ι
  have _ : IsOpenImmersion (Limits.pullback.fst (W l₁).ι (W l₂).ι) :=
    MorphismProperty.pullback_fst _ _ inferInstance
  have _ : IsOpenImmersion g₁₂ := IsOpenImmersion.comp _ _
  have hr : Set.range W₁₂.ι = Set.range g₁₂ := congrArg SetLike.coe
    (show W₁₂.ι.opensRange = g₁₂.opensRange by
      dsimp only [g₁₂]; simp only [Scheme.Hom.opensRange_comp, Scheme.Hom.opensRange_pullbackFst,
        Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]; rfl)
  let eP := IsOpenImmersion.isoOfRangeEq W₁₂.ι g₁₂ hr
  have hf1 : eP.hom ≫ Limits.pullback.fst (W l₁).ι (W l₂).ι = X.homOfLE inf_le_left := by
    rw [← cancel_mono (W l₁).ι, Category.assoc, Scheme.homOfLE_ι]
    exact IsOpenImmersion.isoOfRangeEq_hom_fac W₁₂.ι g₁₂ hr
  have hf2 : eP.hom ≫ Limits.pullback.snd (W l₁).ι (W l₂).ι = X.homOfLE inf_le_right := by
    rw [← cancel_mono (W l₂).ι, Category.assoc, Scheme.homOfLE_ι, ← Limits.pullback.condition]
    exact IsOpenImmersion.isoOfRangeEq_hom_fac W₁₂.ι g₁₂ hr
  exact (cancel_epi eP.hom).mp (((Category.assoc eP.hom _ _).symm.trans
    (congrArg (· ≫ _) hf1)).trans ((chartMor_glue k p C s hs l₁ l₂).trans
      ((congrArg (· ≫ _) hf2.symm).trans (Category.assoc eP.hom _ _))))
private noncomputable def morphismOfCocycleSections (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) {ι : Type u} (C : CocycleData X ι) {n : ℕ}
    (s : Fin (n + 1) → ∀ i : ι, Γ(X, C.U i))
    (hs : ∀ l i j, xRes inf_le_left (s l i) = (C.g i j).val * xRes inf_le_right (s l j))
    (hcov : ∀ (i : ι) (x : X), x ∈ C.U i → ∃ l : Fin (n + 1), x ∈ X.basicOpen (s l i)) :
    X ⟶ projectiveSpace k n :=
  (X.openCoverOfIsOpenCover (fun l => cocycleSecOpen C (s l)) (secOpen_iSup C s hcov)).glueMorphisms
    (fun l => chartMor k p C s hs l ≫ projChartPolyι k n l) (chartMor_pb_glue k p C s hs hcov)
private theorem morOfSec_ι (k : Type u) [CommRing k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    {ι : Type u} (C : CocycleData X ι) {n : ℕ} (s : Fin (n + 1) → ∀ i, Γ(X, C.U i))
    (hs : ∀ l, C.GSec (s l)) (hc : C.GCov s) (l : Fin (n + 1)) :
    (cocycleSecOpen C (s l)).ι ≫ morphismOfCocycleSections k p C s hs hc =
      chartMor k p C s hs l ≫ projChartPolyι k n l :=
  (X.openCoverOfIsOpenCover _ (secOpen_iSup C s hc)).ι_glueMorphisms _
    (chartMor_pb_glue k p C s hs hc) l
private theorem morphismOfCocycleSections_toSpec (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) {ι : Type u} (C : CocycleData X ι) {n : ℕ}
    (s : Fin (n + 1) → ∀ i : ι, Γ(X, C.U i))
    (hs : ∀ l i j, xRes inf_le_left (s l i) = (C.g i j).val * xRes inf_le_right (s l j))
    (hcov : ∀ (i : ι) (x : X), x ∈ C.U i → ∃ l : Fin (n + 1), x ∈ X.basicOpen (s l i)) :
    morphismOfCocycleSections k p C s hs hcov ≫ projectiveSpaceToSpec k n = p :=
  (X.openCoverOfIsOpenCover _ (secOpen_iSup C s hcov)).hom_ext _ _ fun l => by
    change (cocycleSecOpen C (s l)).ι ≫ (_ ≫ _) = (cocycleSecOpen C (s l)).ι ≫ p
    rw [← Category.assoc, morOfSec_ι k p C s hs hcov l, Category.assoc,
      projChartPolyι_toSpec k n l]
    dsimp only [chartMor]; rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show (cocycleChartRingHom k p C s hs l).comp MvPolynomial.C = ((Scheme.ΓSpecIso (.of k)).inv
        ≫ p.appTop ≫ X.presheaf.map (homOfLE (le_top : cocycleSecOpen C (s l) ≤ ⊤)).op).hom
        by ext r; simp [cocycleChartRingHom, xRes],
      CommRingCat.ofHom_hom, Spec.map_comp, Spec.map_comp, ← Category.assoc, ← Category.assoc,
      Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top, Category.assoc, Category.assoc,
      ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
private theorem morOfSec_pre (k : Type u) [CommRing k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    {ι : Type u} (C : CocycleData X ι) {n : ℕ} (s : Fin (n + 1) → ∀ i, Γ(X, C.U i))
    (hs : ∀ l, C.GSec (s l)) (hc : C.GCov s) (l : Fin (n + 1)) :
    morphismOfCocycleSections k p C s hs hc ⁻¹ᵁ projChart k n l = cocycleSecOpen C (s l) := by
  let φ := morphismOfCocycleSections k p C s hs hc
  have hpt (m : Fin (n + 1)) {x : X} (hx : x ∈ cocycleSecOpen C (s m)) :
      φ x = (chartMor k p C s hs m ≫ projChartPolyι k n m) ⟨x, hx⟩ := by
    change ((cocycleSecOpen C (s m)).ι ≫ φ) ⟨x, hx⟩ = _; rw [morOfSec_ι]
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨i, hxi⟩ := C.mem_cov x; obtain ⟨m, hxm⟩ := hc i x hxi
    let Wm := cocycleSecOpen C (s m); have hxW : x ∈ Wm := Opens.mem_iSup.mpr ⟨i, hxm⟩
    by_cases hlm : l = m
    · exact hlm ▸ hxW
    · rw [show (x ∈ φ ⁻¹ᵁ projChart k n l) = (φ x ∈ projChart k n l) from rfl, hpt m hxW] at hx
      have hz : Spec.map (CommRingCat.ofHom (chartEquiv k n m).symm.toRingHom)
          (chartMor k p C s hs m ⟨x, hxW⟩) ∈
          Proj.awayι (polyGrading k n) _ (polyX_mem_one k n m) Nat.one_pos ⁻¹ᵁ
            Proj.basicOpen (polyGrading k n) (MvPolynomial.X l) := hx
      rw [Proj.awayι_preimage_basicOpen _ (polyX_mem_one k n m) Nat.one_pos (polyX_mem_one k n l)
        Nat.one_pos, isLocalizationElem_eq_projAwayCoord k n m l] at hz
      have hy : (chartEquiv k n m).symm (projAwayCoord k n m l) ∉
        (chartMor k p C s hs m ⟨x, hxW⟩).asIdeal := hz
      rw [chartEquiv_symm k n m l hlm] at hy
      let Pm := MvPolynomial {j : Fin (n + 1) // j ≠ m} k
      let fX : Γ(Spec (.of Pm), ⊤) := (Scheme.ΓSpecIso (.of Pm)).inv (MvPolynomial.X ⟨l, hlm⟩)
      have h1 : (⟨x, hxW⟩ : Wm) ∈ chartMor k p C s hs m ⁻¹ᵁ (Spec (.of Pm)).basicOpen fX := by
        rw [basicOpen_eq_of_affine]; exact hy
      have h2a : Wm.toSpecΓ ⟨x, hxW⟩ ∈ (Spec (.of Γ(X, Wm))).basicOpen
          ((Spec.map (CommRingCat.ofHom (cocycleChartRingHom k p C s hs m))).appTop fX) := by
        change _ ∈ (Spec _).basicOpen ((Spec.map _).app ⊤ fX)
        rw [← Scheme.preimage_basicOpen]; exact h1
      rw [(specMap_appTop_ΓSpecIso_inv (cocycleChartRingHom k p C s hs m)
        (MvPolynomial.X ⟨l, hlm⟩)).trans (congrArg (Scheme.ΓSpecIso _).inv
        (cocycleChartRingHom_X k p C s hs m ⟨l, hlm⟩))] at h2a
      have h2b : (⟨x, hxW⟩ : Wm) ∈ Wm.toSpecΓ ⁻¹ᵁ (Spec (.of Γ(X, Wm))).basicOpen
        ((Scheme.ΓSpecIso _).inv (cocycleSecRatio C (s m) (s l) (hs m) (hs l))) := h2a
      rw [basicOpen_eq_of_affine, Scheme.Opens.toSpecΓ_preimage_basicOpen] at h2b
      have hr : x ∈ X.basicOpen (xRes (inf_le_left : Wm ⊓ C.U i ≤ _)
          (cocycleSecRatio C (s m) (s l) (hs m) (hs l))) := by
        rw [xRes_apply, Scheme.basicOpen_res]; exact ⟨⟨hxW, hxi⟩, h2b⟩
      rw [cocycleSecRatio_spec C (s m) (s l) (hs m) (hs l) i, Scheme.basicOpen_mul,
        xRes_apply, Scheme.basicOpen_res] at hr
      exact Opens.mem_iSup.mpr ⟨i, hr.1.2⟩
  · change φ x ∈ projChart k n l; rw [hpt l hx, ← opensRange_projChartPolyι]; exact ⟨_, rfl⟩
private theorem projChartPolyι_app_coord (k : Type u) [CommRing k] (n : ℕ) (l m : Fin (n + 1))
    (hml : m ≠ l) :
    (projChartPolyι k n l).app (projChart k n l)
      (Proj.awayToSection (polyGrading k n) (MvPolynomial.X l) (projAwayCoord k n l m)) =
    (Spec (.of (MvPolynomial {j : Fin (n + 1) // j ≠ l} k))).presheaf.map
      (homOfLE (le_top : projChartPolyι k n l ⁻¹ᵁ projChart k n l ≤ ⊤)).op
      ((Scheme.ΓSpecIso (.of (MvPolynomial {j : Fin (n + 1) // j ≠ l} k))).inv
        (MvPolynomial.X ⟨m, hml⟩)) := by
  let G := polyGrading k n; let cL := projChart k n l
  let cX := projAwayCoord k n l m; let Al := Away G (MvPolynomial.X l)
  let Pl := MvPolynomial {j : Fin (n + 1) // j ≠ l} k
  let eB := Proj.basicOpenIsoSpec G (MvPolynomial.X l) (polyX_mem_one k n l) Nat.one_pos
  let sec := Proj.awayToSection G (MvPolynomial.X l) cX
  have hb : (projChartAwayι k n l).app cL sec =
      (Spec (.of Al)).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso (.of Al)).inv cX) := by
    have ht : eB.hom.app ⊤ ((Scheme.ΓSpecIso (.of Al)).inv cX) = cL.topIso.inv sec := by
      change ((Scheme.ΓSpecIso (.of Al)).inv ≫ (Proj.basicOpenToSpec G _).app ⊤) _ = _
      rw [Proj.basicOpenToSpec_app_top]
      exact ConcreteCategory.congr_hom (Iso.inv_hom_id_assoc (Scheme.ΓSpecIso (.of Al))
        (Proj.awayToSection G _ ≫ (Proj.basicOpen G _).topIso.inv)) _
    have hi := congrArg (eB.inv.app (eB.hom ⁻¹ᵁ ⊤)) ht
    rw [← scheme_comp_app_apply, Scheme.Hom.congr_app eB.inv_hom_id ⊤] at hi
    have htr : cL.toScheme.presheaf.map (homOfLE (le_top : cL.ι ⁻¹ᵁ cL ≤ ⊤)).op
        (cL.topIso.inv sec) = cL.ι.app cL sec := by
      change (cL.topIso.inv ≫ cL.toScheme.presheaf.map (homOfLE le_top).op) sec = _
      simp only [Scheme.Opens.topIso_inv, Scheme.Opens.ι_app]; rfl
    have hni : eB.inv.app (cL.ι ⁻¹ᵁ cL) (cL.toScheme.presheaf.map (homOfLE le_top).op
        (cL.topIso.inv sec)) = (Spec (.of Al)).presheaf.map (homOfLE le_top).op
        (eB.inv.app (eB.hom ⁻¹ᵁ ⊤) (cL.topIso.inv sec)) :=
      ConcreteCategory.congr_hom (eB.inv.naturality (homOfLE (le_top : cL.ι ⁻¹ᵁ cL ≤ ⊤)).op) _
    exact (scheme_comp_app_apply eB.inv cL.ι cL sec).trans ((congrArg _ htr.symm).trans
      (hni.trans ((congrArg _ hi.symm).trans (xRes_comp (X := Spec (.of Al))
        (le_top : eB.inv ⁻¹ᵁ (cL.ι ⁻¹ᵁ cL) ≤ eB.inv ⁻¹ᵁ (eB.hom ⁻¹ᵁ ⊤)) le_top
        ((Scheme.ΓSpecIso (.of Al)).inv cX)))))
  let sp := Spec.map (CommRingCat.ofHom (chartEquiv k n l).symm.toRingHom)
  refine (scheme_comp_app_apply sp (projChartAwayι k n l) cL sec).trans ?_
  rw [hb]; refine (ConcreteCategory.congr_hom (sp.naturality (homOfLE
    (le_top : projChartAwayι k n l ⁻¹ᵁ cL ≤ ⊤)).op) ((Scheme.ΓSpecIso (.of Al)).inv cX)).trans ?_
  change (Spec (.of Pl)).presheaf.map _ _ = (Spec (.of Pl)).presheaf.map _ _; congr 1
  rw [← chartEquiv_symm k n l m hml]
  change ((Scheme.ΓSpecIso (.of Al)).inv ≫ (Spec.map _).appTop) _ = _
  rw [← Scheme.ΓSpecIso_inv_naturality]; rfl
private theorem morOfSec_ratio (k : Type u) [CommRing k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    {ι : Type u} (C : CocycleData X ι) {n : ℕ} (s : Fin (n + 1) → ∀ i, Γ(X, C.U i))
    (hs : ∀ l, C.GSec (s l)) (hc : C.GCov s) (l m : Fin (n + 1)) :
    xRes (le_of_eq (morOfSec_pre k p C s hs hc l).symm)
      ((morphismOfCocycleSections k p C s hs hc).app (projChart k n l)
        (projRatioSec k n m l le_rfl)) = cocycleSecRatio C (s l) (s m) (hs l) (hs m) := by
  by_cases hml : m = l
  · subst hml; rw [projRatioSec_self, map_one, map_one, secRatio_self]
  · let φ := morphismOfCocycleSections k p C s hs hc
    let Wl := cocycleSecOpen C (s l); let cL := projChart k n l; let ιL := projChartPolyι k n l
    have hpre : φ ⁻¹ᵁ cL = Wl := morOfSec_pre k p C s hs hc l
    have hι := morOfSec_ι k p C s hs hc l
    have h1 := ConcreteCategory.congr_hom (Scheme.Hom.congr_app hι cL) (projRatioSec k n m l le_rfl)
    rw [Scheme.Hom.comp_app, Scheme.Hom.comp_app, ← projAwayToSection_coord k n l m] at h1
    let cm := chartMor k p C s hs l
    have heU : Wl.ι ⁻¹ᵁ φ ⁻¹ᵁ cL = cm ⁻¹ᵁ ιL ⁻¹ᵁ cL := by
      rw [← Scheme.Hom.comp_preimage, hι, Scheme.Hom.comp_preimage]
    let Pl := MvPolynomial {j : Fin (n + 1) // j ≠ l} k
    let VPl : (Spec (.of Pl)).Opens := ιL ⁻¹ᵁ cL
    let rlm := cocycleSecRatio C (s l) (s m) (hs l) (hs m)
    let aS := Proj.awayToSection (polyGrading k n) (MvPolynomial.X l) (projAwayCoord k n l m)
    have h1' : Wl.ι.app (φ ⁻¹ᵁ cL) (φ.app cL aS) =
      Wl.toScheme.presheaf.map (eqToHom heU).op (cm.app VPl (ιL.app cL aS)) := h1
    have hch : cm.app VPl ((Spec (.of Pl)).presheaf.map (homOfLE (le_top : VPl ≤ ⊤)).op
          ((Scheme.ΓSpecIso (.of Pl)).inv (MvPolynomial.X ⟨m, hml⟩))) =
        Wl.toScheme.presheaf.map (homOfLE (le_top : cm ⁻¹ᵁ VPl ≤ ⊤)).op (Wl.topIso.inv rlm) := by
      refine (ConcreteCategory.congr_hom (cm.naturality (homOfLE (le_top : VPl ≤ ⊤)).op) _).trans ?_
      change Wl.toScheme.presheaf.map _ (cm.appTop _) = _; congr 1
      exact (scheme_comp_app_apply Wl.toSpecΓ (Spec.map (CommRingCat.ofHom
        (cocycleChartRingHom k p C s hs l))) ⊤ _).trans ((congrArg Wl.toSpecΓ.appTop
          ((specMap_appTop_ΓSpecIso_inv _ _).trans (congrArg (Scheme.ΓSpecIso (.of Γ(X, Wl))).inv
            (cocycleChartRingHom_X k p C s hs l ⟨m, hml⟩)))).trans
          (ConcreteCategory.congr_hom ((congrArg ((Scheme.ΓSpecIso (.of Γ(X, Wl))).inv ≫ ·)
            Wl.toSpecΓ_appTop).trans (Iso.inv_hom_id_assoc _ _)) _))
    rw [show ιL.app cL aS = _ from projChartPolyι_app_coord k n l m hml, hch] at h1'
    let Vw : Wl.toScheme.Opens := Wl.ι ⁻¹ᵁ φ ⁻¹ᵁ cL
    have hmc : Wl.toScheme.presheaf.map (eqToHom heU).op
        (Wl.toScheme.presheaf.map (homOfLE (le_top : cm ⁻¹ᵁ VPl ≤ ⊤)).op (Wl.topIso.inv rlm)) =
        Wl.toScheme.presheaf.map (homOfLE (le_top : Vw ≤ ⊤)).op (Wl.topIso.inv rlm) := by
      change (Wl.toScheme.presheaf.map _ ≫ Wl.toScheme.presheaf.map _) _ = _
      rw [← Functor.map_comp]; rfl
    have him : Wl.ι ''ᵁ Vw = Wl := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, hpre, inf_idem]
    have hlhs : (Wl.ι.appIso Vw).inv (Wl.ι.app (φ ⁻¹ᵁ cL) (φ.app cL aS)) =
        xRes (le_of_eq (him.trans hpre.symm)) (φ.app cL (projRatioSec k n m l le_rfl)) := by
      dsimp only [aS]; rw [projAwayToSection_coord]
      change (Wl.ι.app _ ≫ (Wl.ι.appIso Vw).inv) _ = _; rw [Scheme.Hom.app_appIso_inv]; rfl
    have hrhs : (Wl.ι.appIso Vw).inv
        (Wl.toScheme.presheaf.map (homOfLE (le_top : Vw ≤ ⊤)).op (Wl.topIso.inv rlm)) =
        xRes (le_of_eq him) rlm := by
      have hti : Wl.topIso.inv ≫ (Wl.ι.appIso ⊤).inv = X.presheaf.map (homOfLE (le_of_eq
          (show Wl.ι ''ᵁ (⊤ : Wl.toScheme.Opens) = Wl by
            rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]))).op := by
        rw [Iso.comp_inv_eq, Scheme.Hom.appIso_hom', Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]
        exact (congrArg X.presheaf.map (Subsingleton.elim _ _)).trans (X.presheaf.map_comp _ _)
      have hn : (Wl.ι.appIso ⊤).inv ≫
          X.presheaf.map (homOfLE (Scheme.Hom.image_mono Wl.ι (le_top : Vw ≤ ⊤))).op =
          Wl.toScheme.presheaf.map (homOfLE (le_top : Vw ≤ ⊤)).op ≫ (Wl.ι.appIso Vw).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]; simp; rfl
      change (Wl.toScheme.presheaf.map _ ≫ (Wl.ι.appIso Vw).inv) _ = _; rw [← hn]
      exact (congrArg (xRes (Scheme.Hom.image_mono Wl.ι (le_top : Vw ≤ ⊤)))
        (ConcreteCategory.congr_hom hti rlm)).trans (xRes_comp _ _ rlm)
    simpa only [xRes_comp, xRes_id] using congrArg (xRes (le_of_eq him.symm))
      ((hlhs.symm.trans (congrArg (Wl.ι.appIso Vw).inv (h1'.trans hmc))).trans hrhs)
private noncomputable def morphismOfCocycleSections_pullbackIso (k : Type u) [CommRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) {ι : Type u} (C : CocycleData X ι) {n : ℕ}
    (s : Fin (n + 1) → ∀ i : ι, Γ(X, C.U i))
    (hs : ∀ l i j, xRes inf_le_left (s l i) = (C.g i j).val * xRes inf_le_right (s l j))
    (hcov : ∀ (i : ι) (x : X), x ∈ C.U i → ∃ l : Fin (n + 1), x ∈ X.basicOpen (s l i)) :
    (pullback (morphismOfCocycleSections k p C s hs hcov)).obj (serreTwistOne k n) ≅ C.sheaf :=
  let φ := morphismOfCocycleSections k p C s hs hcov; let C₁ := (serreCocycle k n).pullback φ;
  have hp (l : ULift.{u} (Fin (n + 1))) : C₁.U l = cocycleSecOpen C (s l.down) :=
    morOfSec_pre k p C s hs hcov l.down
  (pullback φ).mapIso (serreTwistOneIso k n) ≪≫ (serreCocycle k n).pullbackIso φ ≪≫
    C₁.cobIso C (fun l i => Units.map (xRes (inf_le_inf_right _ (le_of_eq (hp l)))).toMonoidHom
        (cocycleSecInvUnit C (s l.down) (hs l.down) i)⁻¹)
      (fun l l' i => by
        let V := C₁.U l ⊓ C₁.U l' ⊓ C.U i; let ul' := cocycleSecInvUnit C (s l'.down) (hs l'.down) i
        have hg : (C₁.g l l').val = xRes (inf_le_left.trans (le_of_eq (hp l)))
            (cocycleSecRatio C (s l.down) (s l'.down) (hs l.down) (hs l'.down)) := by
          have hn : φ.app (projChart k n l.down ⊓ projChart k n l'.down)
              (projRatioSec k n l'.down l.down inf_le_left) =
              xRes (inf_le_left : C₁.U l ⊓ C₁.U l' ≤ _)
                (φ.app (projChart k n l.down) (projRatioSec k n l'.down l.down le_rfl)) := by
            rw [← projRatioSec_res k n l'.down l.down le_rfl inf_le_left]
            exact (app_xRes φ inf_le_left _).symm
          exact hn.trans (by rw [← morOfSec_ratio k p C s hs hcov l.down l'.down, xRes_comp]; rfl)
        have hsp := congrArg (xRes (le_inf ((inf_le_left.trans inf_le_left).trans (le_of_eq (hp l)))
          inf_le_right : V ≤ _)) ((cocycleSecRatio_spec C _ _ (hs l.down) (hs l'.down) i).trans
            (mul_comm _ _))
        have hv := congrArg (xRes (le_inf ((inf_le_left.trans inf_le_right).trans
          (le_of_eq (hp l'))) inf_le_right : V ≤ _)) ul'.val_inv
        rw [map_mul, map_one, show ul'.val = xRes inf_le_right _ from rfl, xRes_comp] at hv
        simp only [map_mul, xRes_comp] at hsp
        change xRes inf_le_left (C₁.g l l').val * xRes _ (xRes _ ul'.inv) = xRes _ (xRes _ _)
        rw [hg, xRes_comp, xRes_comp, xRes_comp, hsp, mul_assoc, hv, mul_one]; rfl)
      fun l i i' => by
        let V := C₁.U l ⊓ C.U i ⊓ C.U i'; let ui := cocycleSecInvUnit C (s l.down) (hs l.down) i
        let ui' := cocycleSecInvUnit C (s l.down) (hs l.down) i'
        have hl0 : V ≤ cocycleSecOpen C (s l.down) :=
          (inf_le_left.trans inf_le_left).trans (le_of_eq (hp l))
        have hsl : xRes (le_inf hl0 (inf_le_left.trans inf_le_right)) ui.val =
            xRes (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (C.g i i').val *
            xRes (le_inf hl0 inf_le_right) ui'.val := by
          rw [show ui.val = xRes inf_le_right _ from rfl,
            show ui'.val = xRes inf_le_right _ from rfl, xRes_comp, xRes_comp]
          simpa only [map_mul, xRes_comp] using congrArg (xRes (le_inf
            (inf_le_left.trans inf_le_right) inf_le_right : V ≤ _)) (hs l.down i i')
        change xRes _ (xRes _ ui.inv) * xRes _ (C.g i i').val = xRes _ (xRes _ ui'.inv)
        rw [xRes_comp, xRes_comp, ← unit_can (xRes (le_inf hl0 inf_le_right)) ui' (_ * _),
          mul_assoc (xRes _ ui.inv), ← hsl, ← map_mul, ui.inv_val, map_one, one_mul]
private theorem isClosedImmersion_morphismOfCocycleSections (k : Type u) [CommRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) {ι : Type u} (C : CocycleData X ι) {n : ℕ}
    (s : Fin (n + 1) → ∀ i : ι, Γ(X, C.U i))
    (hs : ∀ l i j, xRes inf_le_left (s l i) = (C.g i j).val * xRes inf_le_right (s l j))
    (hcov : ∀ (i : ι) (x : X), x ∈ C.U i → ∃ l : Fin (n + 1), x ∈ X.basicOpen (s l i))
    (haff : ∀ l : Fin (n + 1), IsAffineOpen (cocycleSecOpen C (s l)))
    (hsurj : ∀ l : Fin (n + 1), Function.Surjective (cocycleChartRingHom k p C s hs l)) :
    IsClosedImmersion (morphismOfCocycleSections k p C s hs hcov) := by
  let φ := morphismOfCocycleSections k p C s hs hcov
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion) _ (iSup_projChart k n)]
  intro l; let ιL := projChartPolyι k n l
  have _ : IsOpenImmersion ιL := isOpenImmersion_projChartPolyι k n l
  let Wl := cocycleSecOpen C (s l); let cL := projChart k n l; let cM := chartMor k p C s hs l
  have hrl : Set.range ιL = Set.range cL.ι := by
    dsimp only [ιL, cL]; rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange,
      opensRange_projChartPolyι k n l, Scheme.Opens.opensRange_ι]
  let eT := (IsOpenImmersion.isoOfRangeEq ιL cL.ι hrl).symm
  let eS := X.isoOfEq (morOfSec_pre k p C s hs hcov l).symm
  have hc : eS.hom ≫ (φ ∣_ cL) ≫ eT.hom = cM := by
    rw [← cancel_mono eT.inv, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      ← cancel_mono cL.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
      show eT.inv = (IsOpenImmersion.isoOfRangeEq ιL cL.ι hrl).hom from rfl,
      IsOpenImmersion.isoOfRangeEq_hom_fac ιL cL.ι hrl, ← Category.assoc, Scheme.isoOfEq_hom_ι]
    exact morOfSec_ι k p C s hs hcov l
  let _ : IsAffine Wl := haff l; have _ : IsIso Wl.toScheme.toSpecΓ := IsAffine.affine
  have _ : IsIso Wl.toSpecΓ := @IsIso.comp_isIso _ _ _ _ _ Wl.toScheme.toSpecΓ
    (Spec.map Wl.topIso.inv) inferInstance inferInstance
  have _ := IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (cocycleChartRingHom k p C s hs l)) (hsurj l)
  have _ : IsClosedImmersion cM := IsClosedImmersion.comp Wl.toSpecΓ _
  have _ : IsClosedImmersion (cM ≫ eT.inv) := IsClosedImmersion.comp cM eT.inv
  rw [show φ ∣_ cL = eS.inv ≫ cM ≫ eT.inv by rw [← hc]; simp [Category.assoc]]
  exact IsClosedImmersion.comp eS.inv _
private theorem isVeryAmpleOver_of_cocycleSections (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) {ι : Type u} (C : CocycleData X ι) {n : ℕ}
    (s : Fin (n + 1) → ∀ i : ι, Γ(X, C.U i))
    (hs : ∀ l i j, xRes inf_le_left (s l i) = (C.g i j).val * xRes inf_le_right (s l j))
    (hcov : ∀ (i : ι) (x : X), x ∈ C.U i → ∃ l : Fin (n + 1), x ∈ X.basicOpen (s l i))
    (haff : ∀ l : Fin (n + 1), IsAffineOpen (cocycleSecOpen C (s l)))
    (hsurj : ∀ l : Fin (n + 1), Function.Surjective (cocycleChartRingHom k p C s hs l)) :
    IsVeryAmpleOver k p C.sheaf :=
  ⟨n, morphismOfCocycleSections k p C s hs hcov, morphismOfCocycleSections_toSpec k p C s hs hcov,
   isClosedImmersion_morphismOfCocycleSections k p C s hs hcov haff hsurj,
   ⟨morphismOfCocycleSections_pullbackIso k p C s hs hcov⟩⟩
end S1cC

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
private theorem basicOpen_eq_of_isUnit {X : Scheme.{u}} {U : X.Opens} {f : Γ(X, U)}
    (hf : IsUnit f) : X.basicOpen f = U := X.toRingedSpace.basicOpen_of_isUnit hf
private theorem subBot (X : Scheme.{u}) : Subsingleton Γ(X, ⊥) :=
  ⟨fun _ _ => xRes_eq_of_cover (fun i : Empty => i.elim) (fun i => i.elim) (by simp)
    fun i => i.elim⟩
private theorem xRes_one {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) : xRes h 1 = 1 :=
  (xRes h).map_one
private theorem preTop {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] {U : Y.Opens}
    (h : f.opensRange ≤ U) :
    f ⁻¹ᵁ U = ⊤ := top_le_iff.mp fun y _ => h ⟨y, rfl⟩
private theorem mapId {X : Scheme.{u}} {U V : X.Opens} (f : op U ⟶ op V) (g : op V ⟶ op U)
    (x : Γ(X, U)) : X.presheaf.map g (X.presheaf.map f x) = x :=
  ConcreteCategory.congr_hom ((X.presheaf.map_comp f g).symm.trans
    ((congrArg X.presheaf.map (Subsingleton.elim _ _)).trans (X.presheaf.map_id _))) x
private theorem appNat {X Y : Scheme.{u}} (f : X ⟶ Y) {U V : Y.Opens} (h : V ≤ U) (r : Γ(Y, U)) :
    xRes (Scheme.Hom.preimage_mono f h) (f.app U r) = f.app V (xRes h r) :=
  (ConcreteCategory.congr_hom (f.naturality (homOfLE h).op) r).symm
private theorem boResLe {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) (f : Γ(X, U)) :
    X.basicOpen (xRes h f) ≤ X.basicOpen f :=
  (le_of_eq (X.basicOpen_res f (homOfLE h).op)).trans inf_le_right
private noncomputable def serrePbIso (k : Type u) [CommRing k] {X : Scheme.{u}} {d : ℕ}
    (f : X ⟶ projectiveSpace k d) :=
  ((serreCocycle k d).pullbackIso f).symm ≪≫
    (Scheme.Modules.pullback f).mapIso (serreTwistOneIso k d).symm
private theorem invPull {X Y : Scheme.{u}} (f : X ⟶ Y) {L : Y.Modules}
    (hL : IsInvertibleSheaf L) : IsInvertibleSheaf ((Scheme.Modules.pullback f).obj L) :=
  let ⟨C, ⟨e⟩⟩ := exists_cocycleData_of_isInvertibleSheaf hL
  isInvertibleSheaf_of_iso ((C.pullbackIso f).symm ≪≫ (Scheme.Modules.pullback f).mapIso e.symm)
    (C.pullback f).isInvertibleSheaf
private noncomputable def pbEq {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z}
    (e : f ≫ g = h) (L : Z.Modules) :=
  (Scheme.Modules.pullbackComp f g).app L ≪≫ (Scheme.Modules.pullbackCongr e).app L
private theorem ratioBasic (k : Type u) [CommRing k] (n : ℕ) (a b : Fin (n + 1)) :
    (projectiveSpace k n).basicOpen (projRatioSec k n a b le_rfl) =
      projChart k n b ⊓ projChart k n a := by
  let G := polyGrading k n; let _ : GradedAlgebra G := MvPolynomial.gradedAlgebra
  let xb : MvPolynomial (Fin (n + 1)) k := MvPolynomial.X b; have hb1 := polyX_mem_one k n b
  let P := projectiveSpace k n; let U := projChart k n b
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · have hxb : x ∈ U := P.basicOpen_le _ hx
    have hr : (projChartAwayι k n b).opensRange = U := Proj.opensRange_awayι G xb hb1 Nat.one_pos
    obtain ⟨y, rfl⟩ : x ∈ (projChartAwayι k n b).opensRange := hr.symm ▸ hxb
    let Ab := HomogeneousLocalization.Away G xb; let eA := Scheme.ΓSpecIso (.of Ab)
    let c := projAwayCoord k n b a; let g := eA.inv c
    let eB := Proj.basicOpenIsoSpec G xb hb1 Nat.one_pos; let sc := Proj.awayToSection G xb c
    have htop : eB.hom.app ⊤ g = U.topIso.inv sc := by
      change (eA.inv ≫ (Proj.basicOpenToSpec G xb).app ⊤) c = _; rw [Proj.basicOpenToSpec_app_top]
      exact ConcreteCategory.congr_hom (Iso.inv_hom_id_assoc eA _) c
    have hinv : eB.inv.app (eB.hom ⁻¹ᵁ ⊤) (U.topIso.inv sc) = xRes le_top g := by
      rw [← htop, ← scheme_comp_app_apply, Scheme.Hom.congr_app eB.inv_hom_id ⊤]; rfl
    have htr : U.toScheme.presheaf.map (homOfLE (le_top : U.ι ⁻¹ᵁ U ≤ ⊤)).op (U.topIso.inv sc) =
        U.ι.app U sc := by
      change (U.topIso.inv ≫ U.toScheme.presheaf.map (homOfLE le_top).op) sc = _
      simp only [Scheme.Opens.topIso_inv, Scheme.Opens.ι_app]; rfl
    have happ : (projChartAwayι k n b).app U sc = xRes le_top g :=
      (scheme_comp_app_apply eB.inv U.ι U sc).trans ((congrArg _ htr.symm).trans
        ((ConcreteCategory.congr_hom (eB.inv.naturality (homOfLE (le_top : U.ι ⁻¹ᵁ U ≤ ⊤)).op)
          _).trans ((congrArg _ hinv).trans (xRes_comp (X := Spec (.of Ab))
            (le_top : eB.inv ⁻¹ᵁ (U.ι ⁻¹ᵁ U) ≤ eB.inv ⁻¹ᵁ (eB.hom ⁻¹ᵁ ⊤))
            (le_top : eB.inv ⁻¹ᵁ (eB.hom ⁻¹ᵁ ⊤) ≤ ⊤) g))))
    have hy : y ∈ projChartAwayι k n b ⁻¹ᵁ P.basicOpen (projRatioSec k n a b le_rfl) := hx
    rw [Scheme.preimage_basicOpen, ← projAwayToSection_coord, happ] at hy
    change y ∈ (Spec (.of Ab)).basicOpen _ at hy
    rw [xRes_apply, Scheme.basicOpen_res, AlgebraicGeometry.basicOpen_eq_of_affine] at hy
    refine ⟨hxb, ?_⟩; change y ∈ Proj.awayι G xb hb1 Nat.one_pos ⁻¹ᵁ Proj.basicOpen G _
    rw [Proj.awayι_preimage_basicOpen G hb1 Nat.one_pos (polyX_mem_one k n a) Nat.one_pos,
      isLocalizationElem_eq_projAwayCoord k n b a]; exact hy.2
  · have hu : IsUnit (xRes (inf_le_left : U ⊓ projChart k n a ≤ U)
        (projRatioSec k n a b le_rfl)) := IsUnit.of_mul_eq_one
      (projRatioSec k n b a inf_le_right) (by rw [projRatioSec_res, projRatioSec_mul,
        projRatioSec_self])
    have hm : x ∈ P.basicOpen (xRes (inf_le_left : U ⊓ projChart k n a ≤ U)
        (projRatioSec k n a b le_rfl)) := by rwa [basicOpen_eq_of_isUnit hu]
    rw [xRes_apply, Scheme.basicOpen_res] at hm; exact hm.2
private noncomputable def specOpenEqTopIso (R : Type u) [CommRing R] {V : (Spec (.of R)).Opens}
    (hV : V = ⊤) : Γ(Spec (.of R), V) ≅ .of R :=
  (Spec (.of R)).presheaf.mapIso (eqToIso hV.symm).op ≪≫ Scheme.ΓSpecIso (.of R)
private theorem projChartPolyι_app_ratio (k : Type u) [CommRing k] (n : ℕ) (b : Fin (n + 1))
    (j : {j : Fin (n + 1) // j ≠ b}) : (specOpenEqTopIso (MvPolynomial {m : Fin (n + 1) // m ≠ b} k)
      (by have _ := isOpenImmersion_projChartPolyι k n b
          exact preTop (projChartPolyι k n b) (le_of_eq (opensRange_projChartPolyι k n b)))).hom
      ((projChartPolyι k n b).app (projChart k n b) (projRatioSec k n j.1 b le_rfl)) =
      MvPolynomial.X j := by
  let Pb := MvPolynomial {m : Fin (n + 1) // m ≠ b} k
  have _ := isOpenImmersion_projChartPolyι k n b
  have hV := preTop (projChartPolyι k n b) (le_of_eq (opensRange_projChartPolyι k n b))
  change (Scheme.ΓSpecIso (.of Pb)).hom ((Spec (.of Pb)).presheaf.map (eqToHom hV.symm).op
    ((projChartPolyι k n b).app (projChart k n b) (projRatioSec k n j.1 b le_rfl))) = _
  rw [← projAwayToSection_coord, projChartPolyι_app_coord k n b j.1 j.2]
  exact (congrArg (Scheme.ΓSpecIso (.of Pb)).hom (mapId (X := Spec (.of Pb)) _ _ _)).trans
    (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of Pb)) _)
private theorem cocycleChartRingHom_C (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) {ι : Type u} (C : CocycleData X ι) {n : ℕ}
    (s : Fin (n + 1) → ∀ i : ι, Γ(X, C.U i))
    (hs : ∀ l i j, xRes inf_le_left (s l i) = (C.g i j).val * xRes inf_le_right (s l j))
    (l : Fin (n + 1)) (r : k) : cocycleChartRingHom k p C s hs l (MvPolynomial.C r) =
      xRes le_top (p.appTop ((Scheme.ΓSpecIso (.of k)).inv r)) := MvPolynomial.eval₂Hom_C _ _ r
private noncomputable def unitRightIso {X : Scheme.{u}} {L : X.Modules}
    (hL : IsInvertibleSheaf L) : tensorSheaf L (SheafOfModules.unit X.ringCatSheaf) ≅ L := by
  let hC := exists_cocycleData_of_isInvertibleSheaf hL
  let C := hC.choose; let e : L ≅ C.sheaf := Classical.choice hC.choose_spec
  clear_value e; clear_value C; let Cu := CocycleData.unit X X C.U C.cover
  exact tensorSheafCongr e (CocycleData.unitIso C.U C.cover).symm ≪≫
    C.tensorSameIso Cu rfl ≪≫ (C.mulSame Cu rfl).refineIso C id
      (fun _ => le_rfl) (fun i j => by
        exact ((congrArg (_ * ·) (xRes_one le_rfl)).trans (mul_one _)).trans (xRes_id _).symm) ≪≫
        e.symm
private theorem CocycleData.pullback_mkGlobalSection {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type u}
    (C : CocycleData Y ι) (s : ∀ i : ι, Γ(Y, C.U i))
    (hs : ∀ i j : ι, xRes inf_le_left (s i) = (C.g i j).val * xRes inf_le_right (s j))
    (hs' : ∀ i j : ι, xRes (inf_le_left : (C.pullback f).U i ⊓ (C.pullback f).U j ≤ _)
      (f.app (C.U i) (s i)) = ((C.pullback f).g i j).val *
        xRes (inf_le_right : (C.pullback f).U i ⊓ (C.pullback f).U j ≤ _) (f.app (C.U j) (s j))) :
    (pullbackUnitIso f).inv ≫ (Scheme.Modules.pullback f).map (C.mkGlobalSection s hs) ≫
      (C.pullbackIso f).hom =
      (C.pullback f).mkGlobalSection (fun i => f.app (C.U i) (s i)) hs' := by
  let D := C.pullback f; let σ := C.mkGlobalSection s hs
  have hst : σ ≫ C.pullbackAdjHom f =
      (unitHomEquivTop ((Scheme.Modules.pushforward f).obj D.sheaf)).symm
        ((unitHomEquivTop D.sheaf) (D.mkGlobalSection (fun i => f.app (C.U i) (s i)) hs')) := by
    apply (unitHomEquivTop ((Scheme.Modules.pushforward f).obj D.sheaf)).injective
    refine (Subtype.ext (funext fun i => ?_)).trans
      ((unitHomEquivTop ((Scheme.Modules.pushforward f).obj D.sheaf)).apply_symm_apply _).symm
    have h1 : ((unitHomEquivTop D.sheaf) (D.mkGlobalSection _ hs')).1 i =
        xRes inf_le_right (f.app (C.U i) (s i)) :=
      congrFun (congrArg Subtype.val ((unitHomEquivTop D.sheaf).apply_symm_apply _)) i
    have h2 : ((unitHomEquivTop ((Scheme.Modules.pushforward f).obj D.sheaf))
        (σ ≫ C.pullbackAdjHom f)).1 i = f.app (⊤ ⊓ C.U i) (xRes inf_le_right (s i)) :=
      congrArg (f.app (⊤ ⊓ C.U i)).hom (congrFun (congrArg Subtype.val
        ((unitHomEquivTop C.sheaf).apply_symm_apply _)) i)
    exact h2.trans ((appNat f inf_le_right (s i)).symm.trans h1.symm)
  apply (pullbackUnitHomEquiv f D.sheaf).symm.injective
  refine (((pullbackUnitHomEquiv_symm_comp f (𝟙 _) _).trans
    (congrArg (pullbackUnitHomEquiv f D.sheaf).symm (Category.id_comp _))).symm.trans
      (Iso.hom_inv_id_assoc (pullbackUnitIso f) _)).trans ?_
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  exact (adj.homEquiv (SheafOfModules.unit Y.ringCatSheaf) D.sheaf).injective
    (((adj.homEquiv_naturality_left σ (C.pullbackIso f).hom).trans
      (congrArg (σ ≫ ·) ((adj.homEquiv C.sheaf D.sheaf).apply_symm_apply _))).trans
      (hst.trans ((adj.homEquiv _ _).apply_symm_apply _).symm))
private theorem rangePullMap {X Y S X' Y' : Scheme.{u}} (i₁ : X ⟶ X') (i₂ : Y ⟶ Y')
    (f' : X' ⟶ S) (g' : Y' ⟶ S) [IsOpenImmersion i₁] [IsOpenImmersion i₂] :
    (pullback.map (i₁ ≫ f') (i₂ ≫ g') f' g' i₁ i₂ (𝟙 S) (Category.comp_id _)
      (Category.comp_id _)).opensRange =
      (pullback.fst f' g' ⁻¹ᵁ i₁.opensRange) ⊓ (pullback.snd f' g' ⁻¹ᵁ i₂.opensRange) := by
  let p1 := pullback.fst f' g'; let p2 := pullback.snd f' g'
  let M := pullback.map (i₁ ≫ f') (i₂ ≫ g') f' g' i₁ i₂ (𝟙 S)
    (Category.comp_id _) (Category.comp_id _)
  refine Opens.ext (Set.ext fun z => ⟨?_, ?_⟩)
  · rintro ⟨w, rfl⟩; exact ⟨⟨(pullback.fst (i₁ ≫ f') (i₂ ≫ g')) w, by
        change (pullback.fst (i₁ ≫ f') (i₂ ≫ g') ≫ i₁) w = (M ≫ p1) w; rw [pullback.lift_fst]⟩,
      ⟨(pullback.snd (i₁ ≫ f') (i₂ ≫ g')) w, by
        change (pullback.snd (i₁ ≫ f') (i₂ ≫ g') ≫ i₂) w = (M ≫ p2) w; rw [pullback.lift_snd]⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; let f1 := pullback.fst p1 i₁
    obtain ⟨w₁, rfl⟩ : z ∈ f1.opensRange := by
      rw [Scheme.Hom.opensRange_pullbackFst]; exact ⟨x, hx⟩
    let s1 := pullback.snd (i₁ ≫ f') g'
    let e₁ := pullbackSymmetry p1 i₁ ≪≫ pullbackRightPullbackFstIso f' g' i₁
    have hs : e₁.hom ≫ s1 = f1 ≫ p2 := by
      dsimp only [e₁, s1, p1, p2, Iso.trans_hom]; rw [Category.assoc,
        pullbackRightPullbackFstIso_hom_snd, pullbackSymmetry_hom_comp_snd_assoc]
    obtain ⟨w₂, hw₂⟩ : e₁.hom w₁ ∈ (pullback.fst s1 i₂).opensRange := by
      rw [Scheme.Hom.opensRange_pullbackFst]
      exact ⟨y, hy.trans (congrFun (congrArg (fun h : _ ⟶ Y' => (h : _ → Y')) hs) w₁).symm⟩
    let q : pullback s1 i₂ ⟶ pullback (i₁ ≫ f') (i₂ ≫ g') :=
      pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _)
        (by rw [Category.assoc, pullback.condition, pullback.condition_assoc])
    have hfac : q ≫ M = pullback.fst s1 i₂ ≫ e₁.inv ≫ f1 := by
      apply pullback.hom_ext
      · simp only [q, M, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
        have he1 : e₁.inv ≫ f1 ≫ p1 = pullback.fst (i₁ ≫ f') g' ≫ i₁ := by
          dsimp only [e₁, p1, Iso.trans_inv]; rw [Category.assoc,
            pullbackSymmetry_inv_comp_fst_assoc, ← pullback.condition,
            pullbackRightPullbackFstIso_inv_fst_assoc]
        rw [he1]
      · dsimp only [q, M]; rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
          Category.assoc, Category.assoc]
        exact pullback.condition.symm.trans (congrArg _ ((e₁.inv_comp_eq).mpr hs.symm).symm)
    refine ⟨q w₂, ?_⟩; change (q ≫ M) w₂ = _; rw [hfac]
    exact congrArg f1 (by
      change (pullback.fst s1 i₂ ≫ e₁.inv) w₂ = w₁
      refine (congrArg e₁.inv hw₂).trans ?_
      change (e₁.hom ≫ e₁.inv) w₁ = w₁; rw [e₁.hom_inv_id]; rfl)
open Algebra.TensorProduct in
private theorem pullSpecOpen (k : Type u) [CommRing k] {X₁ X₂ : Scheme.{u}}
    (p₁ : X₁ ⟶ Spec (.of k)) (p₂ : X₂ ⟶ Spec (.of k)) {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    [Algebra k R₁] [Algebra k R₂] (i₁ : Spec (.of R₁) ⟶ X₁) (i₂ : Spec (.of R₂) ⟶ X₂)
    [IsOpenImmersion i₁] [IsOpenImmersion i₂]
    (hi₁ : i₁ ≫ p₁ = Spec.map (CommRingCat.ofHom (algebraMap k R₁)))
    (hi₂ : i₂ ≫ p₂ = Spec.map (CommRingCat.ofHom (algebraMap k R₂))) :
    ∃ (ψ : Spec (.of (TensorProduct k R₁ R₂)) ⟶ pullback p₁ p₂) (_ : IsOpenImmersion ψ),
      ψ.opensRange = (pullback.fst p₁ p₂ ⁻¹ᵁ i₁.opensRange) ⊓
        (pullback.snd p₁ p₂ ⁻¹ᵁ i₂.opensRange) ∧
      ψ ≫ pullback.fst p₁ p₂ = Spec.map (CommRingCat.ofHom includeLeftRingHom) ≫ i₁ ∧
      ψ ≫ pullback.snd p₁ p₂ = Spec.map (CommRingCat.ofHom
        (includeRight (R := k) (A := R₁) (B := R₂)).toRingHom) ≫ i₂ := by
  let M₀ := pullback.map (i₁ ≫ p₁) (i₂ ≫ p₂) p₁ p₂ i₁ i₂ (𝟙 _)
    (Category.comp_id _) (Category.comp_id _)
  let e := pullback.congrHom hi₁.symm hi₂.symm
  have h1 : e.hom ≫ M₀ ≫ pullback.fst p₁ p₂ = pullback.fst _ _ ≫ i₁ :=
    (congrArg (e.hom ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst_assoc _ _ _ i₁).trans (congrArg (· ≫ i₁) (Category.comp_id _)))
  have h2 : e.hom ≫ M₀ ≫ pullback.snd p₁ p₂ = pullback.snd _ _ ≫ i₂ :=
    (congrArg (e.hom ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((pullback.lift_snd_assoc _ _ _ i₂).trans (congrArg (· ≫ i₂) (Category.comp_id _)))
  have hr : ((pullbackSpecIso k R₁ R₂).inv ≫ e.hom ≫ M₀).opensRange =
      (pullback.fst p₁ p₂ ⁻¹ᵁ i₁.opensRange) ⊓ (pullback.snd p₁ p₂ ⁻¹ᵁ i₂.opensRange) :=
    (Scheme.Hom.opensRange_comp_of_isIso ((pullbackSpecIso k R₁ R₂).inv ≫ e.hom) M₀).trans
      (rangePullMap i₁ i₂ p₁ p₂)
  have ho : IsOpenImmersion ((pullbackSpecIso k R₁ R₂).inv ≫ e.hom ≫ M₀) := inferInstance
  exact ⟨(pullbackSpecIso k R₁ R₂).inv ≫ e.hom ≫ M₀, ho, hr,
    (Category.assoc _ _ _).trans ((congrArg _ ((Category.assoc _ _ _).trans h1)).trans
      ((pullbackSpecIso k R₁ R₂).inv_comp_eq.mpr
        (pullbackSpecIso_hom_fst_assoc k R₁ R₂ i₁).symm)),
    (Category.assoc _ _ _).trans ((congrArg _ ((Category.assoc _ _ _).trans h2)).trans
      ((pullbackSpecIso k R₁ R₂).inv_comp_eq.mpr
        (pullbackSpecIso_hom_snd_assoc k R₁ R₂ i₂).symm))⟩
private def segIdx (m n : ℕ) : Fin (m + 1) × Fin (n + 1) ≃ Fin ((m + 1) * (n + 1) - 1 + 1) :=
  finProdFinEquiv.trans (finCongr
    (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos n))).symm)
private theorem topIsoComp {S T : Type u} [CommRing S] [CommRing T] {Y : Scheme.{u}}
    (q : Spec (.of S) ⟶ Y) (g : S →+* T) {U : Y.Opens} (hq : q ⁻¹ᵁ U = ⊤)
    (h : (Spec.map (CommRingCat.ofHom g) ≫ q) ⁻¹ᵁ U = ⊤) (r : Γ(Y, U)) :
    (specOpenEqTopIso T h).hom ((Spec.map (CommRingCat.ofHom g) ≫ q).app U r) =
      g ((specOpenEqTopIso S hq).hom (q.app U r)) := by
  let fS := Spec.map (CommRingCat.ofHom g); exact (congrArg (Scheme.ΓSpecIso (.of T)).hom ((congrArg
    ((Spec (.of T)).presheaf.map (eqToHom h.symm).op) ((congrArg (fS.app _)
      (mapId (X := Spec (.of S)) (eqToHom hq.symm).op (homOfLE (le_of_eq hq)).op _).symm).trans
        (ConcreteCategory.congr_hom (fS.naturality (homOfLE (le_of_eq hq)).op) _))).trans
          (mapId (X := Spec (.of T)) _ _ _))).trans
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom g)) _)
open Algebra.TensorProduct MvPolynomial in
private theorem surjTpMv {k S A : Type u} [CommRing k] [CommRing S] [CommRing A] {ι₁ ι₂ : Type}
    (φ : S →+* A) (eΓ : A ≃+* TensorProduct k (MvPolynomial ι₁ k) (MvPolynomial ι₂ k))
    (hC : ∀ r : k, ∃ s, eΓ (φ s) = algebraMap k _ r)
    (hL : ∀ i : ι₁, ∃ s, eΓ (φ s) = includeLeftRingHom (X i))
    (hR : ∀ j : ι₂, ∃ s, eΓ (φ s) = includeRight (X j)) : Function.Surjective φ := by
  let TR := TensorProduct k (MvPolynomial ι₁ k) (MvPolynomial ι₂ k)
  let B : Subring TR := φ.range.map eΓ.toRingHom
  have hCm (r : k) : algebraMap k TR r ∈ B := let ⟨s, hs⟩ := hC r; ⟨φ s, ⟨s, rfl⟩, hs⟩
  let iR : MvPolynomial ι₂ k →ₐ[k] TR := includeRight
  have mv {ι : Type} (f : MvPolynomial ι k →+* TR) (fc : ∀ r, f (C r) = algebraMap k TR r)
      (fx : ∀ i, ∃ s, eΓ (φ s) = f (X i)) (p) : f p ∈ B :=
    @induction_on k _ _ (fun p => f p ∈ B) p (fun r => (fc r).symm ▸ hCm r)
      (fun _ _ x y => by rw [map_add]; exact B.add_mem x y) fun _ i hp => by
        rw [map_mul]; obtain ⟨s, hs⟩ := fx i; exact B.mul_mem hp ⟨φ s, ⟨s, rfl⟩, hs⟩
  intro y; obtain ⟨_, ⟨z, rfl⟩, hu⟩ : eΓ y ∈ B := TensorProduct.induction_on (eΓ y) B.zero_mem
    (fun p q => by
      rw [show (p ⊗ₜ[k] q : TR) = includeLeftRingHom p * iR.toRingHom q by
        change p ⊗ₜ[k] q = (p ⊗ₜ[k] 1) * (1 ⊗ₜ[k] q); rw [tmul_mul_tmul, mul_one, one_mul]]
      exact B.mul_mem (mv includeLeftRingHom (fun _ => rfl) hL p)
        (mv iR.toRingHom (fun r => (congrArg ((1 : MvPolynomial ι₁ k) ⊗ₜ[k] ·)
          (Algebra.algebraMap_eq_smul_one r)).trans ((TensorProduct.tmul_smul r
            (1 : MvPolynomial ι₁ k) (1 : MvPolynomial ι₂ k)).trans
              (Algebra.algebraMap_eq_smul_one r).symm)) hR q)) fun _ _ => B.add_mem
  exact ⟨z, eΓ.injective hu⟩
private theorem topIsoRatio {k T : Type u} [CommRing k] [CommRing T] {d : ℕ} {c : Fin (d + 1)}
    (g : MvPolynomial {j : Fin (d + 1) // j ≠ c} k →+* T) {P : Scheme.{u}} (ψ : Spec (.of T) ⟶ P)
    (pr : P ⟶ projectiveSpace k d)
    (hψ : ψ ≫ pr = Spec.map (CommRingCat.ofHom g) ≫ projChartPolyι k d c)
    (hgt : ψ ⁻¹ᵁ (pr ⁻¹ᵁ projChart k d c) = ⊤) (i : {j : Fin (d + 1) // j ≠ c}) :
    (specOpenEqTopIso T hgt).hom ((ψ ≫ pr).app (projChart k d c) (projRatioSec k d i.1 c le_rfl)) =
      g (MvPolynomial.X i) :=
  (congrArg (Scheme.ΓSpecIso (.of T)).hom (by
    rw [Scheme.Hom.congr_app hψ _, CommRingCat.comp_apply]
    have _ := isOpenImmersion_projChartPolyι k d c
    let m₁ := (eqToHom (congrArg (· ⁻¹ᵁ projChart k d c) hψ)).op
    let m₂ := (eqToHom hgt.symm).op
    exact (ConcreteCategory.congr_hom ((Spec (.of T)).presheaf.map_comp m₁ m₂).symm _).trans
      (congrArg (fun u => (Spec (.of T)).presheaf.map u _)
        (Subsingleton.elim (m₁ ≫ m₂)
          (eqToHom ((congrArg (· ⁻¹ᵁ projChart k d c) hψ).symm.trans hgt).symm).op)))).trans
    ((topIsoComp _ g (preTop _ (le_of_eq (opensRange_projChartPolyι k d c)))
      ((congrArg (· ⁻¹ᵁ projChart k d c) hψ).symm.trans hgt) _).trans
      (congrArg g (projChartPolyι_app_ratio k d c i)))
private noncomputable def segFst (k : Type u) [CommRing k] (m n : ℕ) :=
  pullback.fst (projectiveSpaceToSpec k m) (projectiveSpaceToSpec k n)
private noncomputable def segSnd (k : Type u) [CommRing k] (m n : ℕ) :=
  pullback.snd (projectiveSpaceToSpec k m) (projectiveSpaceToSpec k n)
private noncomputable def segCoc (k : Type u) [CommRing k] (m n : ℕ) :=
  ((serreCocycle k m).pullback (segFst k m n)).mul ((serreCocycle k n).pullback (segSnd k m n))
private noncomputable def segSec (k : Type u) [CommRing k] (m n : ℕ)
    (l : Fin ((m + 1) * (n + 1) - 1 + 1)) (ij) :
    Γ(pullback (projectiveSpaceToSpec k m) (projectiveSpaceToSpec k n), (segCoc k m n).U ij) :=
  xRes inf_le_left ((segFst k m n).app _
    (projRatioSec k m ((segIdx m n).symm l).1 ij.1.down le_rfl)) *
  xRes inf_le_right ((segSnd k m n).app _
    (projRatioSec k n ((segIdx m n).symm l).2 ij.2.down le_rfl))
open Algebra.TensorProduct in
private theorem segreChart (k : Type u) [CommRing k] (m n : ℕ)
    (hs : ∀ l ij ij', xRes inf_le_left (segSec k m n l ij) =
      ((segCoc k m n).g ij ij').val * xRes inf_le_right (segSec k m n l ij'))
    (hso : ∀ l, cocycleSecOpen (segCoc k m n) (segSec k m n l) = (segFst k m n ⁻¹ᵁ
        projChart k m ((segIdx m n).symm l).1) ⊓
      (segSnd k m n ⁻¹ᵁ
        projChart k n ((segIdx m n).symm l).2)) (l : Fin ((m + 1) * (n + 1) - 1 + 1)) :
    IsAffineOpen (cocycleSecOpen (segCoc k m n) (segSec k m n l)) ∧
      Function.Surjective (cocycleChartRingHom k (segFst k m n ≫ projectiveSpaceToSpec k m)
        (segCoc k m n) (segSec k m n) hs l) := by
  let Q := projectiveSpaceToSpec k; let pI := projChartPolyι k; let P := pullback (Q m) (Q n)
  let fst : P ⟶ _ := pullback.fst _ _; let snd : P ⟶ _ := pullback.snd _ _
  let pP := fst ≫ Q m; let C := segCoc k m n; let s := segSec k m n
  let eI := segIdx m n; let a := (eI.symm l).1; let b := (eI.symm l).2
  have _ : IsOpenImmersion (pI m a) := isOpenImmersion_projChartPolyι k m a
  have _ : IsOpenImmersion (pI n b) := isOpenImmersion_projChartPolyι k n b
  obtain ⟨ψ, _, hψr, hψ1, hψ2⟩ := pullSpecOpen k (Q m) (Q n) (pI m a) (pI n b)
    (projChartPolyι_toSpec k m a) (projChartPolyι_toSpec k n b)
  rw [opensRange_projChartPolyι, opensRange_projChartPolyι] at hψr
  let W := cocycleSecOpen C (s l); have hWl : W = ψ.opensRange := (hso l).trans hψr.symm
  refine ⟨show IsAffineOpen W from hWl.symm ▸ isAffineOpen_opensRange ψ, ?_⟩
  let TR := TensorProduct k (MvPolynomial {i : Fin (m + 1) // i ≠ a} k)
    (MvPolynomial {j : Fin (n + 1) // j ≠ b} k)
  let ST := Spec (.of TR); let eT := Scheme.ΓSpecIso (.of TR)
  let ij₀ : ULift.{u} (Fin (m + 1)) × ULift.{u} (Fin (n + 1)) := (⟨a⟩, ⟨b⟩)
  have hWe : W = C.U ij₀ := hso l; have _ : IsIso (ψ.app W) := ψ.isIso_app W (le_of_eq hWl)
  have hψW : ψ ⁻¹ᵁ W = ⊤ := preTop ψ (le_of_eq hWl.symm)
  let eΓ : Γ(P, W) ≃+* TR := (asIso (ψ.app W) ≪≫ specOpenEqTopIso TR hψW).commRingCatIsoToRingEquiv
  have hnat {Z : Scheme.{u}} (g : P ⟶ Z) {V : Z.Opens} (hV : W ≤ g ⁻¹ᵁ V)
      (hgt : ψ ⁻¹ᵁ (g ⁻¹ᵁ V) = ⊤) (r : Γ(Z, V)) :
      eΓ (xRes hV (g.app V r)) = (specOpenEqTopIso TR hgt).hom ((ψ ≫ g).app V r) := by
    change eT.hom (ST.presheaf.map (eqToHom hψW.symm).op
      (ψ.app W (xRes hV (g.app V r)))) = eT.hom
        (ST.presheaf.map (eqToHom hgt.symm).op (ψ.app _ (g.app V r)))
    rw [← appNat ψ hV (g.app V r)]; congr 1
  clear_value eΓ
  let φ := cocycleChartRingHom k pP C s hs l
  have hX (p : Fin (m + 1) × Fin (n + 1)) (hne : eI p ≠ l) :
      φ (MvPolynomial.X ⟨eI p, hne⟩) = xRes (le_of_eq hWe) (s (eI p) ij₀) := by
    rw [cocycleChartRingHom_X]
    have hsl : s l ij₀ = 1 := by
      dsimp only [s, segSec]; rw [projRatioSec_self, projRatioSec_self,
        map_one, map_one, map_one, map_one]; exact mul_one 1
    have hu : (cocycleSecInvUnit C (s l) (hs l) ij₀).inv = 1 := (Units.eq_inv_of_mul_eq_one_left
      ((congrArg (· * 1) ((IsUnit.unit_spec _).trans (by rw [hsl, xRes_one]))).trans
        (mul_one 1))).symm
    have h1 := congrArg (xRes (le_inf le_rfl (le_of_eq hWe) : W ≤ W ⊓ C.U ij₀))
      (cocycleSecRatio_spec C (s l) (s (eI p)) (hs l) (hs (eI p)) ij₀)
    rw [hu, mul_one] at h1; simpa only [xRes_comp, xRes_id] using h1
  have hneP {p} (h : p ≠ eI.symm l) : eI p ≠ l := fun e =>
    h ((eI.symm_apply_apply p).symm.trans (congrArg eI.symm e))
  refine surjTpMv φ eΓ (fun r => ⟨MvPolynomial.C r, ?_⟩)
    (fun i => ⟨MvPolynomial.X ⟨eI (i.1, b), hneP fun h => i.2 (congrArg Prod.fst h)⟩, ?_⟩)
    fun j => ⟨MvPolynomial.X ⟨eI (a, j.1), hneP fun h => j.2 (congrArg Prod.snd h)⟩, ?_⟩
  · have hψp : ψ ≫ pP = Spec.map (CommRingCat.ofHom (algebraMap k TR)) := by
      change ψ ≫ fst ≫ _ = _; rw [← Category.assoc, hψ1, Category.assoc, projChartPolyι_toSpec,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
    rw [cocycleChartRingHom_C]; refine (hnat pP (V := ⊤) le_top rfl _).trans ?_
    change eT.hom (ST.presheaf.map (eqToHom rfl).op ((ψ ≫ pP).appTop _)) = _
    rw [eqToHom_refl, op_id, ST.presheaf.map_id, CommRingCat.id_apply, hψp,
      specMap_appTop_ΓSpecIso_inv, Iso.inv_hom_id_apply]
  · clear_value φ
    have hle : W ≤ fst ⁻¹ᵁ projChart k m a := (le_of_eq hWe).trans inf_le_left
    have hgt := top_le_iff.mp (hψW.symm.le.trans (Scheme.Hom.preimage_mono ψ hle))
    have hs1 : s (eI (i.1, b)) ij₀ =
        xRes inf_le_left (fst.app (projChart k m a) (projRatioSec k m i.1 a le_rfl)) := by
      dsimp only [s, segSec, eI]; rw [Equiv.symm_apply_apply, projRatioSec_self,
        map_one, map_one]; exact mul_one _
    rw [hX, hs1]; exact (congrArg eΓ (xRes_comp _ _ _)).trans
      ((hnat fst hle hgt (projRatioSec k m i.1 a le_rfl)).trans
        (topIsoRatio (T := TR) (Algebra.TensorProduct.includeLeftRingHom (R := k))
          ψ fst hψ1 hgt i))
  · clear_value φ
    have hle : W ≤ snd ⁻¹ᵁ projChart k n b := (le_of_eq hWe).trans inf_le_right
    have hgt := top_le_iff.mp (hψW.symm.le.trans (Scheme.Hom.preimage_mono ψ hle))
    have hs2 : s (eI (a, j.1)) ij₀ =
        xRes inf_le_right (snd.app (projChart k n b) (projRatioSec k n j.1 b le_rfl)) := by
      dsimp only [s, segSec, eI]; rw [Equiv.symm_apply_apply, projRatioSec_self,
        map_one, map_one]; exact one_mul _
    rw [hX, hs2]; exact (congrArg eΓ (xRes_comp _ _ _)).trans
      ((hnat snd hle hgt (projRatioSec k n j.1 b le_rfl)).trans
      (topIsoRatio (T := TR) (includeRight (R := k) (A := MvPolynomial _ k)
        (B := MvPolynomial _ k)).toRingHom ψ snd hψ2 hgt j))
private theorem existsSegre (k : Type u) [CommRing k] (m n : ℕ) :
    let P := pullback (projectiveSpaceToSpec k m) (projectiveSpaceToSpec k n)
    let fst : P ⟶ projectiveSpace k m := pullback.fst _ _
    let snd : P ⟶ projectiveSpace k n := pullback.snd _ _; let N := (m + 1) * (n + 1) - 1
    ∃ (σ : P ⟶ projectiveSpace k N) (_ : IsClosedImmersion σ),
      σ ≫ projectiveSpaceToSpec k N = fst ≫ projectiveSpaceToSpec k m ∧
      Nonempty ((Scheme.Modules.pullback σ).obj (serreTwistOne k N) ≅
        tensorSheaf ((Scheme.Modules.pullback fst).obj (serreTwistOne k m))
          ((Scheme.Modules.pullback snd).obj (serreTwistOne k n))) := by
  intro P fst snd N; let pP := fst ≫ projectiveSpaceToSpec k m
  let pC := projChart k; let C := segCoc k m n
  let eI := segIdx m n; let s := segSec k m n
  have hs (l ij ij') : xRes (inf_le_left : C.U ij ⊓ C.U ij' ≤ C.U ij) (s l ij) =
      (C.g ij ij').val * xRes inf_le_right (s l ij') := by
    have hf {d} (f : P ⟶ projectiveSpace k d) (x y c : Fin (d + 1))
        (hx : C.U ij ⊓ C.U ij' ≤ f ⁻¹ᵁ pC d x)
        (hy : C.U ij ⊓ C.U ij' ≤ f ⁻¹ᵁ pC d y) :
        xRes hx (f.app _ (projRatioSec k d c x le_rfl)) =
          xRes (le_inf hx hy) (f.app (pC d x ⊓ pC d y) (projRatioSec k d y x inf_le_left)) *
          xRes hy (f.app _ (projRatioSec k d c y le_rfl)) := by
      have er {z} (h : pC d x ⊓ pC d y ≤ pC d z)
          (hz : C.U ij ⊓ C.U ij' ≤ f ⁻¹ᵁ pC d z) :
          xRes hz (f.app _ (projRatioSec k d c z le_rfl)) =
            xRes (le_inf hx hy) (f.app _ (projRatioSec k d c z h)) :=
        (xRes_comp (le_inf hx hy) (Scheme.Hom.preimage_mono f h) _).symm.trans
          (congrArg (xRes _) ((appNat f h _).trans (congrArg (f.app _) (projRatioSec_res ..))))
      exact (er inf_le_left hx).trans ((congrArg (xRes (le_inf hx hy))
        ((congrArg (f.app _).hom ((projRatioSec_mul k d c y x inf_le_right inf_le_left).symm.trans
          (mul_comm _ _))).trans ((f.app _).hom.map_mul _ _))).trans
        (((xRes _).map_mul _ _).trans (congrArg (_ * ·) (er inf_le_right hy).symm)))
    exact ((xRes _).map_mul _ _).trans (((congrArg₂ (· * ·)
      ((xRes_comp _ _ _).trans (hf fst _ _ _ (inf_le_left.trans inf_le_left)
        (inf_le_right.trans inf_le_left)))
      ((xRes_comp _ _ _).trans (hf snd _ _ _ (inf_le_left.trans inf_le_right)
        (inf_le_right.trans inf_le_right)))).trans (mul_mul_mul_comm _ _ _ _)).trans
      (congrArg (_ * ·) (((xRes _).map_mul _ _).trans
        (congrArg₂ (· * ·) (xRes_comp _ _ _) (xRes_comp _ _ _))).symm))
  have hbo (l ij) : P.basicOpen (s l ij) = C.U ij ⊓
      ((fst ⁻¹ᵁ pC m (eI.symm l).1) ⊓ (snd ⁻¹ᵁ pC n (eI.symm l).2)) := by
    refine (RingedSpace.basicOpen_mul P.toRingedSpace _ _).trans
      ((congrArg₂ (· ⊓ ·) (P.basicOpen_res _ _) (P.basicOpen_res _ _)).trans ?_)
    rw [← Scheme.preimage_basicOpen, ← Scheme.preimage_basicOpen, ratioBasic, ratioBasic]
    exact Opens.ext (Set.ext fun _ => ⟨fun h => ⟨⟨h.1.1.1, h.1.1.2⟩, h.1.2.2, h.2.2.2⟩,
      fun h => ⟨⟨h.1, h.1.1, h.2.1⟩, h.1, h.1.2, h.2.2⟩⟩)
  have hso (l) : cocycleSecOpen C (s l) =
      (fst ⁻¹ᵁ pC m (eI.symm l).1) ⊓ (snd ⁻¹ᵁ pC n (eI.symm l).2) :=
    le_antisymm (iSup_le fun _ => by rw [hbo]; exact inf_le_right) fun _ hz =>
      Opens.mem_iSup.mpr ⟨(⟨(eI.symm l).1⟩, ⟨(eI.symm l).2⟩), by rw [hbo]; exact ⟨hz, hz⟩⟩
  have hcov (ij) (z : P) (hz : z ∈ C.U ij) : ∃ l, z ∈ P.basicOpen (s l ij) :=
    ⟨eI (ij.1.down, ij.2.down), by rw [hbo, Equiv.symm_apply_apply]; exact ⟨hz, hz⟩⟩
  have hc := segreChart k m n hs hso
  have _ := isClosedImmersion_morphismOfCocycleSections k pP C s hs hcov
    (fun l => (hc l).1) fun l => (hc l).2
  exact ⟨morphismOfCocycleSections k pP C s hs hcov, inferInstance,
    morphismOfCocycleSections_toSpec k pP C s hs hcov,
    ⟨morphismOfCocycleSections_pullbackIso k pP C s hs hcov ≪≫
      (CocycleData.tensorIso _ _).symm ≪≫ tensorSheafCongr (serrePbIso k fst) (serrePbIso k snd)⟩⟩
private theorem vaTensorFgg (k : Type u) [CommRing k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    {L M : X.Modules} (hLi : IsInvertibleSheaf L) (hLg : IsFinitelyGloballyGenerated L)
    (hM : IsVeryAmpleOver k p M) : IsVeryAmpleOver k p (tensorSheaf L M) := by
  obtain ⟨C, ⟨eL⟩⟩ := exists_cocycleData_of_isInvertibleSheaf hLi; obtain ⟨mr, sm, hsm, hcm⟩ :=
    C.isFinitelyGloballyGenerated_iff.mp (isFinitelyGloballyGenerated_of_iso eL hLg)
  by_cases hX : IsEmpty X
  · obtain ⟨n, ι, hιp, hι, ⟨eM⟩⟩ := hM
    have hs (F : X.Modules) (W : X.Opensᵒᵖ) : Subsingleton (F.val.obj W) := by
      obtain ⟨W⟩ := W; obtain rfl : W = ⊥ := Opens.ext (Set.eq_empty_of_isEmpty _)
      have _ : Subsingleton (X.ringCatSheaf.obj.obj (op ⊥)) := subBot X
      exact Module.subsingleton (X.ringCatSheaf.obj.obj (op ⊥)) _
    have ze {A B : X.Modules} (f : A ⟶ B) : f = 0 := SheafOfModules.hom_ext
      (PresheafOfModules.hom_ext fun W =>
        ModuleCat.hom_ext (LinearMap.ext fun _ => (hs B W).elim _ _))
    exact ⟨n, ι, hιp, hι, ⟨eM ≪≫ ⟨0, 0, (ze _).trans (ze _).symm, (ze _).trans (ze _).symm⟩⟩⟩
  · have hmp : 0 < mr := Nat.pos_of_ne_zero fun h0 => by
      subst h0; obtain ⟨x⟩ := not_isEmpty_iff.mp hX
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ i, C.U i from C.cover.symm ▸ trivial)
      exact Fin.elim0 (hcm i x hi).choose
    let m := mr - 1; have hme : m + 1 = mr := Nat.sub_add_cancel hmp
    let s' (l : Fin (m + 1)) := sm (l.cast hme); have hs' (l : Fin (m + 1)) := hsm (l.cast hme)
    have hc' (i) (x : X) (hx : x ∈ C.U i) : ∃ l, x ∈ X.basicOpen (s' l i) :=
      let ⟨l, hl⟩ := hcm i x hx; ⟨l.cast hme.symm, by simpa [s'] using hl⟩
    let φ := morphismOfCocycleSections k p C s' hs' hc'
    have hφp := morphismOfCocycleSections_toSpec k p C s' hs' hc'
    obtain ⟨n, ι, hιp, _, ⟨eι⟩⟩ := hM; obtain ⟨σ, _, hσp, ⟨eσ⟩⟩ := existsSegre k m n
    let Q := projectiveSpaceToSpec k; let γ := pullback.lift φ ι (hφp.trans hιp.symm)
    have _ := isProper_projectiveSpaceToSpec k m
    have _ : IsClosedImmersion (γ ≫ pullback.snd (Q m) (Q n)) := by
      have h : γ ≫ pullback.snd (Q m) (Q n) = ι := pullback.lift_snd _ _ _
      rw [h]; infer_instance
    have _ := IsClosedImmersion.of_comp γ (pullback.snd (Q m) (Q n))
    exact ⟨(m + 1) * (n + 1) - 1, γ ≫ σ, by
      rw [Category.assoc, hσp, ← Category.assoc, pullback.lift_fst, hφp], inferInstance,
      ⟨((Scheme.Modules.pullbackComp γ σ).app _).symm ≪≫ (Scheme.Modules.pullback γ).mapIso eσ ≪≫
        pullbackTensorIso γ (invPull _ (isInvertibleSheaf_serreTwistOne k m))
          (invPull _ (isInvertibleSheaf_serreTwistOne k n)) ≪≫ tensorSheafCongr
          (pbEq γ _ (pullback.lift_fst _ _ _) _ ≪≫
            morphismOfCocycleSections_pullbackIso k p C s' hs' hc' ≪≫ eL.symm)
          (pbEq γ _ (pullback.lift_snd _ _ _) _ ≪≫ eι)⟩⟩
private theorem vaTensor (k : Type u) [CommRing k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    {L M : X.Modules} (hL : IsVeryAmpleOver k p L) (hM : IsVeryAmpleOver k p M) :
    IsVeryAmpleOver k p (tensorSheaf L M) :=
  vaTensorFgg k p (isInvertibleSheaf_of_isVeryAmpleOver hL)
    (isFinitelyGloballyGenerated_of_isVeryAmpleOver hL) hM
private theorem fggTensor {X : Scheme.{u}} {L M : X.Modules} (hLi : IsInvertibleSheaf L)
    (hMi : IsInvertibleSheaf M) (hL : IsFinitelyGloballyGenerated L)
    (hM : IsFinitelyGloballyGenerated M) : IsFinitelyGloballyGenerated (tensorSheaf L M) := by
  obtain ⟨C₁, ⟨e₁⟩⟩ := exists_cocycleData_of_isInvertibleSheaf hLi
  obtain ⟨C₂, ⟨e₂⟩⟩ := exists_cocycleData_of_isInvertibleSheaf hMi; obtain ⟨m, s₁, hs₁, hc₁⟩ :=
    C₁.isFinitelyGloballyGenerated_iff.mp (isFinitelyGloballyGenerated_of_iso e₁ hL)
  obtain ⟨n, s₂, hs₂, hc₂⟩ :=
    C₂.isFinitelyGloballyGenerated_iff.mp (isFinitelyGloballyGenerated_of_iso e₂ hM)
  let e : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv; refine isFinitelyGloballyGenerated_of_iso
    ((C₁.tensorIso C₂).symm ≪≫ tensorSheafCongr e₁.symm e₂.symm)
    ((C₁.mul C₂).isFinitelyGloballyGenerated_iff.mpr ⟨m * n, fun l ij =>
      xRes inf_le_left (s₁ (e.symm l).1 ij.1) * xRes inf_le_right (s₂ (e.symm l).2 ij.2),
      fun l ij ij' => ?_, fun ij x hx => ?_⟩)
  · have e1 := congrArg (xRes (inf_le_inf inf_le_left inf_le_left :
      (C₁.mul C₂).U ij ⊓ (C₁.mul C₂).U ij' ≤ _)) (hs₁ (e.symm l).1 ij.1 ij'.1)
    have e2 := congrArg (xRes (inf_le_inf inf_le_right inf_le_right :
      (C₁.mul C₂).U ij ⊓ (C₁.mul C₂).U ij' ≤ _)) (hs₂ (e.symm l).2 ij.2 ij'.2)
    simp only [map_mul, xRes_comp] at e1 e2
    exact ((xRes _).map_mul _ _).trans (((congrArg₂ (· * ·) ((xRes_comp _ _ _).trans e1)
      ((xRes_comp _ _ _).trans e2)).trans (mul_mul_mul_comm _ _ _ _)).trans (congrArg (_ * ·)
        (((xRes _).map_mul _ _).trans (congrArg₂ (· * ·) (xRes_comp _ _ _)
          (xRes_comp _ _ _))).symm))
  · obtain ⟨a, ha⟩ := hc₁ ij.1 x hx.1; obtain ⟨b, hb⟩ := hc₂ ij.2 x hx.2
    have hbo : x ∈ X.basicOpen (xRes (inf_le_left : C₁.U ij.1 ⊓ C₂.U ij.2 ≤ _) (s₁ a ij.1) *
        xRes inf_le_right (s₂ b ij.2)) := by
      rw [X.basicOpen_mul, xRes_apply, Scheme.basicOpen_res, xRes_apply, Scheme.basicOpen_res]
      exact ⟨⟨hx, ha⟩, hx, hb⟩
    refine ⟨e (a, b), ?_⟩
    change x ∈ X.basicOpen (xRes _ (s₁ (e.symm (e (a, b))).1 ij.1) *
      xRes _ (s₂ (e.symm (e (a, b))).2 ij.2))
    rw [e.symm_apply_apply]; exact hbo
private theorem affTrivCov {X : Scheme.{u}} {α : Type u} (C : CocycleData X α) {V : X.Opens}
    (hV : IsAffineOpen V) : ∃ (k : ℕ) (h : Fin k → Γ(X, V)) (idx : Fin k → α),
      (∀ r, X.basicOpen (h r) ≤ C.U (idx r)) ∧ (⨆ r, X.basicOpen (h r)) = V := by
  have hp (x : V) : ∃ p : Γ(X, V) × α, X.basicOpen p.1 ≤ C.U p.2 ∧ x.1 ∈ X.basicOpen p.1 := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show x.1 ∈ ⨆ i, C.U i from C.cover.symm ▸ trivial)
    obtain ⟨f, hf, hxf⟩ := hV.exists_basicOpen_le (⟨x.1, x.2, hi⟩ : (V ⊓ C.U i : X.Opens)) x.2
    exact ⟨(f, i), hf.trans inf_le_right, hxf⟩
  obtain ⟨F, hF⟩ := hV.isCompact.elim_finite_subcover
    (fun x : V => (X.basicOpen (hp x).choose.1 : Set X))
    (fun _ => (X.basicOpen _).isOpen) fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, (hp _).choose_spec.2⟩
  let e := F.equivFin
  refine ⟨F.card, fun r => (hp (e.symm r).1).choose.1, fun r => (hp (e.symm r).1).choose.2,
    fun r => (hp (e.symm r).1).choose_spec.1,
    le_antisymm (iSup_le fun _ => X.basicOpen_le _) fun y hy => ?_⟩
  obtain ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.mp (hF hy)
  exact Opens.mem_iSup.mpr ⟨e ⟨x, hxF⟩, by simpa using hyx⟩
private noncomputable def secMul {X : Scheme.{u}} {α : Type u} (C : CocycleData X α)
    {W : X.Opens} (r : Γ(X, W)) (s : C.secSubgroup W) : C.secSubgroup W :=
  ⟨fun i => xRes inf_le_left r * s.1 i, fun i j => by simp only [map_mul, xRes_comp, s.2 i j]; ring⟩
private theorem awayZero {X : Scheme.{u}} {α : Type u} (C : CocycleData X α) {V : X.Opens}
    (hV : IsAffineOpen V) (f : Γ(X, V)) (s : C.secSubgroup V)
    (hs : ∀ i, xRes (inf_le_inf_right (C.U i) (X.basicOpen_le f)) (s.1 i) = 0) :
    ∃ N : ℕ, ∀ i, xRes (inf_le_left : V ⊓ C.U i ≤ V) (f ^ N) * s.1 i = 0 := by
  obtain ⟨k, h, idx, hle, hcov⟩ := affTrivCov C hV
  let bo {U} := @Scheme.basicOpen X U; let bl {U} := @Scheme.basicOpen_le X U
  have hk (r) : ∃ n : ℕ, xRes (bl (h r)) f ^ n *
      xRes (le_inf (bl (h r)) (hle r)) (s.1 (idx r)) = 0 := by
    let fr := xRes (bl (h r)) f; have _ := (hV.basicOpen (h r)).isLocalization_basicOpen fr
    have h0 := congrArg (xRes (le_inf (boResLe (bl (h r)) f) ((bl fr).trans (hle r)))) (hs (idx r))
    rw [map_zero, xRes_comp] at h0
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers fr) _).mp
      (show algebraMap Γ(X, bo (h r)) Γ(X, bo fr)
          (xRes (le_inf (bl (h r)) (hle r)) (s.1 (idx r))) = algebraMap _ _ 0 by
        rw [map_zero]; exact (xRes_comp _ _ (s.1 (idx r))).trans h0)
    exact ⟨n, by simpa only [mul_zero] using hn⟩
  choose nr hnr using hk; let N : ℕ := Finset.univ.sup nr
  refine ⟨N, fun i => xRes_eq_of_cover (fun r => bo (h r) ⊓ C.U i)
    (fun r => inf_le_inf_right _ (bl (h r)))
    (le_antisymm (iSup_le fun _ => inf_le_inf_right _ (bl _)) fun y hy =>
      let ⟨r, hr⟩ := Opens.mem_iSup.mp (show y ∈ ⨆ r, bo (h r) from hcov.symm ▸ hy.1)
      Opens.mem_iSup.mpr ⟨r, hr, hy.2⟩) fun r => ?_⟩
  have hkr := congrArg (xRes (inf_le_left : bo (h r) ⊓ C.U i ≤ _)) (hnr r)
  simp only [map_mul, map_pow, map_zero, xRes_comp] at hkr
  rw [map_zero, map_mul, xRes_comp, C.isSec_le s.2 (inf_le_left.trans (bl (h r)))
    inf_le_right (inf_le_left.trans (hle r)), show f ^ N = f ^ (N - nr r) * f ^ nr r by
      rw [← pow_add, Nat.sub_add_cancel (Finset.le_sup (f := nr) (Finset.mem_univ r))],
    map_mul, map_pow, map_pow, mul_mul_mul_comm, hkr, mul_zero]
private theorem awaySurj {X : Scheme.{u}} {α : Type u} (C : CocycleData X α) {V : X.Opens}
    (hV : IsAffineOpen V) (f : Γ(X, V)) (t : C.secSubgroup (X.basicOpen f)) :
    ∃ (N : ℕ) (s : C.secSubgroup V),
      ∀ i, xRes (inf_le_inf_right (C.U i) (X.basicOpen_le f)) (s.1 i) =
        xRes inf_le_left (xRes (X.basicOpen_le f) f ^ N) * t.1 i := by
  obtain ⟨k, h, idx, hle, hcov⟩ := affTrivCov C hV
  let bo {U} := @Scheme.basicOpen X U; let bl {U} := @Scheme.basicOpen_le X U
  let iR {A B} (i) (p : A ≤ B) : A ⊓ C.U i ≤ B ⊓ C.U i := inf_le_inf_right (C.U i) p
  let fr (r) := xRes (bl (h r)) f
  have hlf (r) : ∃ (n : ℕ) (a : Γ(X, bo (h r))), xRes (bl (fr r)) a = xRes (bl (fr r)) (fr r) ^ n *
        xRes (le_inf (boResLe _ f) ((bl _).trans (hle r))) (t.1 (idx r)) := by
    have _ := (hV.basicOpen (h r)).isLocalization_basicOpen (fr r)
    let tr := xRes (le_inf (boResLe (bl (h r)) f) ((bl (fr r)).trans (hle r))) (t.1 (idx r))
    obtain ⟨⟨a, _, n, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers (fr r)) tr
    exact ⟨n, a, by rw [← show tr * xRes (bl (fr r)) (fr r ^ n) =
      xRes (bl (fr r)) a from ha, map_pow, mul_comm]⟩
  choose nr ar har using hlf; let N₁ : ℕ := Finset.univ.sup nr
  let sr (r) := C.trivSec (idx r) (hle r) (fr r ^ (N₁ - nr r) * ar r)
  have hsr (r i) : xRes (iR i (bl (fr r))) ((sr r).1 i) = xRes (iR i (boResLe (bl (h r)) f))
        (xRes inf_le_left (xRes (bl f) f ^ N₁) * t.1 i) := by
    dsimp only [sr, CocycleData.trivSec]
    have ha := congrArg (xRes (inf_le_left : bo (fr r) ⊓ C.U i ≤ _)) (har r)
    have ht := C.isSec_le (i := i) (j := idx r) t.2 (inf_le_left.trans (boResLe (bl (h r)) f))
      inf_le_right (inf_le_left.trans ((bl (fr r)).trans (hle r)))
    simp only [fr, map_mul, map_pow, xRes_comp] at ha ⊢; rw [ha, ht, ← mul_assoc (_ ^ _),
      ← pow_add, Nat.sub_add_cancel (Finset.le_sup (f := nr) (Finset.mem_univ r))]
    exact mul_left_comm _ _ _
  have w1 (r₁ r₂) : bo (h r₁ * h r₂) ≤ bo (h r₁) :=
    (le_of_eq (X.basicOpen_mul _ _)).trans inf_le_left
  have w2 (r₁ r₂) : bo (h r₁ * h r₂) ≤ bo (h r₂) :=
    (le_of_eq (X.basicOpen_mul _ _)).trans inf_le_right
  choose md hmd using fun p : Fin k × Fin k => awayZero C (hV.basicOpen (h p.1 * h p.2))
    (xRes (bl _) f)
    ((show C.secSubgroup _ from C.sheaf.val.map (homOfLE (w1 p.1 p.2)).op (sr p.1)) -
     (show C.secSubgroup _ from C.sheaf.val.map (homOfLE (w2 p.1 p.2)).op (sr p.2))) fun i => by
      have hl {r} (hw : bo (h p.1 * h p.2) ≤ bo (h r)) :
          X.basicOpen (xRes (bl (h p.1 * h p.2)) f) ≤ X.basicOpen (fr r) := by
        dsimp only [fr]; rw [xRes_apply, X.basicOpen_res, xRes_apply, X.basicOpen_res]
        exact inf_le_inf_right _ hw
      have e1 := congrArg (xRes (iR i (hl (w1 p.1 p.2)))) (hsr p.1 i)
      have e2 := congrArg (xRes (iR i (hl (w2 p.1 p.2)))) (hsr p.2 i)
      change xRes _ (xRes _ ((sr p.1).1 i) - xRes _ ((sr p.2).1 i)) = 0
      simp only [map_sub, xRes_comp] at e1 e2 ⊢; exact sub_eq_zero.mpr (e1.trans e2.symm)
  let N₂ : ℕ := Finset.univ.sup md; obtain ⟨s, hs⟩ := mod_glue_of_cover C.sheaf (fun r => bo (h r))
    (fun r => bl (h r)) hcov (fun r => secMul C (fr r ^ N₂) (sr r)) fun r₁ r₂ =>
      Subtype.ext (funext fun i => by
        have h0 := congrArg (xRes (iR i (le_of_eq (X.basicOpen_mul _ _).symm))) (hmd (r₁, r₂) i)
        change xRes _ (xRes _ (xRes _ f ^ md (r₁, r₂)) * (xRes _ ((sr r₁).1 i) -
          xRes _ ((sr r₂).1 i))) = xRes _ 0 at h0
        simp only [map_mul, map_sub, map_pow, map_zero, xRes_comp] at h0
        change xRes _ (xRes _ (fr r₁ ^ N₂) * _) = xRes _ (xRes _ (fr r₂ ^ N₂) * _)
        simp only [fr, map_mul, map_pow, xRes_comp]
        have hN : N₂ = N₂ - md (r₁, r₂) + md (r₁, r₂) :=
          (Nat.sub_add_cancel (Finset.le_sup (f := md) (Finset.mem_univ (r₁, r₂)))).symm
        rw [← sub_eq_zero, ← mul_sub, hN, pow_add, mul_assoc, h0, mul_zero])
  let s₀ : C.secSubgroup V := s
  refine ⟨N₂ + N₁, s₀, fun i => xRes_eq_of_cover (fun r => bo (fr r) ⊓ C.U i)
    (fun r => inf_le_inf_right _ (boResLe _ f))
    (le_antisymm (iSup_le fun _ => inf_le_inf_right _ (boResLe _ f)) fun y hy => by
      obtain ⟨r, hr⟩ := Opens.mem_iSup.mp (show y ∈ ⨆ r, bo (h r) from hcov.symm ▸ bl f hy.1)
      exact Opens.mem_iSup.mpr ⟨r, show y ∈ X.basicOpen (fr r) by
        dsimp only [fr]; rw [xRes_apply, X.basicOpen_res]; exact ⟨hr, hy.1⟩, hy.2⟩) fun r => ?_⟩
  have he : xRes _ (s₀.1 i) = xRes _ (fr r ^ N₂) * (sr r).1 i :=
    congrFun (congrArg Subtype.val (hs r)) i
  have h1 := congrArg (xRes (iR i (bl (fr r)))) he
  have h2 := hsr r i; simp only [fr, map_mul, map_pow, xRes_comp] at h1 h2 ⊢
  rw [h1, h2, pow_add]; ring
private theorem chartExt {X : Scheme.{u}} {α : Type u} (C : CocycleData X α) {n : ℕ}
    (V : Fin (n + 1) → X.Opens) (hV : ∀ b, IsAffineOpen (V b))
    (z : Fin (n + 1) → ∀ b, Γ(X, V b)) (hzb : ∀ a b, X.basicOpen (z a b) = V b ⊓ V a)
    (hzs : ∀ a, z a a = 1) (hzm : ∀ a b c {W : X.Opens} (hb : W ≤ V b) (hc : W ≤ V c),
      xRes hb (z a b) = xRes hc (z a c) * xRes hb (z c b))
    (a : Fin (n + 1)) (t : C.secSubgroup (V a)) :
    ∃ q₀ : ℕ, ∀ q, q₀ ≤ q → ∃ u : ∀ b, C.secSubgroup (V b), u a = t ∧ ∀ b c i,
      xRes (inf_le_inf_right (C.U i) inf_le_left : (V b ⊓ V c) ⊓ C.U i ≤ V b ⊓ C.U i) ((u b).1 i) =
        xRes (inf_le_left.trans inf_le_left) (z c b) ^ q *
          xRes (inf_le_inf_right (C.U i) inf_le_right) ((u c).1 i) := by
  let bo {U} := @Scheme.basicOpen X U; let bl {U} := @Scheme.basicOpen_le X U
  let iR {A B} (i) (p : A ≤ B) : A ⊓ C.U i ≤ B ⊓ C.U i := inf_le_inf_right (C.U i) p
  choose nb sb hsb using fun b => awaySurj C (hV b) (z a b)
    (C.sheaf.val.map (homOfLE ((le_of_eq (hzb a b)).trans inf_le_right)).op t)
  let N₁ : ℕ := Finset.univ.sup nb; let wb (b) : C.secSubgroup (V b) :=
    if h : b = a then h ▸ t else secMul C (z a b ^ (N₁ - nb b)) (sb b)
  have hwb (b i) : xRes (iR i inf_le_left : (V b ⊓ V a) ⊓ C.U i ≤ _)
      ((wb b).1 i) = xRes (inf_le_left.trans inf_le_left) (z a b) ^ N₁ *
        xRes (iR i inf_le_right) (t.1 i) := by
    by_cases h : b = a
    · subst h; simp only [wb, ↓reduceDIte, hzs, map_one, one_pow, one_mul]
    · simp only [wb, dif_neg h, secMul]
      have hs : xRes _ ((sb b).1 i) = xRes _ (xRes _ (z a b) ^ nb b) * xRes _ (t.1 i) := hsb b i
      have hs' := congrArg (xRes (iR i (le_of_eq (hzb a b).symm))) hs
      simp only [map_mul, map_pow, xRes_comp] at hs' ⊢; rw [hs', ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (Finset.le_sup (f := nb) (Finset.mem_univ b))]
  have w1 (b c) : bo (z c b) ≤ V b := bl _
  have w2 (b c) : bo (z c b) ≤ V c := (le_of_eq (hzb c b)).trans inf_le_right
  choose md hmd using fun p : Fin (n + 1) × Fin (n + 1) => awayZero C ((hV p.1).basicOpen _)
    (xRes (w1 p.1 p.2) (z a p.1))
    ((show C.secSubgroup _ from C.sheaf.val.map (homOfLE (w1 p.1 p.2)).op (wb p.1)) -
      secMul C (xRes (w1 p.1 p.2) (z p.2 p.1) ^ N₁)
        (show C.secSubgroup _ from C.sheaf.val.map (homOfLE (w2 p.1 p.2)).op (wb p.2))) fun i => by
      let fb := xRes (w1 p.1 p.2) (z a p.1); have hbf : X.basicOpen fb = bo (z p.2 p.1) ⊓ V a := by
        dsimp only [fb]; rw [xRes_apply, Scheme.basicOpen_res, hzb, ← inf_assoc,
          inf_eq_left.mpr (w1 p.1 p.2)]
      have eb := congrArg (xRes (iR i
        (le_inf ((bl fb).trans (w1 p.1 p.2)) ((le_of_eq hbf).trans inf_le_right))))
        (hwb p.1 i)
      have ec := congrArg (xRes (iR i
        (le_inf ((bl fb).trans (w2 p.1 p.2)) ((le_of_eq hbf).trans inf_le_right))))
        (hwb p.2 i)
      change xRes _ (xRes _ ((wb p.1).1 i) - xRes _ (xRes _ (z p.2 p.1) ^ N₁) *
        xRes _ ((wb p.2).1 i)) = 0
      simp only [map_sub, map_mul, map_pow, xRes_comp] at eb ec ⊢
      rw [eb, ec, hzm a p.1 p.2 (inf_le_left.trans ((bl fb).trans (w1 p.1 p.2)))
        (inf_le_left.trans ((bl fb).trans (w2 p.1 p.2))), mul_pow]; ring
  let N₂ : ℕ := Finset.univ.sup md
  refine ⟨N₁ + N₂, fun q hq => ⟨fun b => secMul C (z a b ^ (q - N₁)) (wb b), Subtype.ext
    (funext fun _ => by simp only [secMul, wb, ↓reduceDIte, hzs, one_pow, map_one, one_mul]),
    fun b c i => ?_⟩⟩
  have hm : md (b, c) ≤ q - N₁ := by
    have := Finset.le_sup (f := md) (Finset.mem_univ (b, c)); omega
  have hd := congrArg (xRes (iR i (le_of_eq (hzb c b).symm))) (hmd (b, c) i)
  change xRes _ (xRes _ (xRes _ (z a b) ^ md (b, c)) * (xRes _ ((wb b).1 i) -
    xRes _ (xRes _ (z c b) ^ N₁) * xRes _ ((wb c).1 i))) = xRes _ 0 at hd
  simp only [map_zero, map_mul, map_sub, map_pow, xRes_comp] at hd
  simp only [secMul, map_mul, map_pow, xRes_comp]
  let hl : (V b ⊓ V c) ⊓ C.U i ≤ V b := inf_le_left.trans inf_le_left
  let hr : (V b ⊓ V c) ⊓ C.U i ≤ V c := inf_le_left.trans inf_le_right
  let Wb := xRes (iR i inf_le_left : (V b ⊓ V c) ⊓ C.U i ≤ _) ((wb b).1 i)
  let Wc := xRes (iR i inf_le_right : (V b ⊓ V c) ⊓ C.U i ≤ _) ((wb c).1 i)
  have hp : xRes hl (z c b) ^ q = xRes hl (z c b) ^ (q - N₁) * xRes hl (z c b) ^ N₁ := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [← sub_eq_zero, show xRes hl (z a b) ^ (q - N₁) * Wb - xRes hl (z c b) ^ q *
      (xRes hr (z a c) ^ (q - N₁) * Wc) = xRes hl (z a b) ^ (q - N₁) *
        (Wb - xRes hl (z c b) ^ N₁ * Wc) by rw [hp, hzm a b c hl hr, mul_pow]; ring,
    ← Nat.sub_add_cancel hm, pow_add, mul_assoc, hd, mul_zero]
private theorem existsFggThresh (k : Type u) [CommRing k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    {L M : X.Modules} (hL : IsInvertibleSheaf L) (hM : IsVeryAmpleOver k p M) :
    ∃ q₀ : ℕ, ∀ q, q₀ ≤ q → IsFinitelyGloballyGenerated (tensorSheaf L (tensorPower M q)) := by
  obtain ⟨C, ⟨eL⟩⟩ := exists_cocycleData_of_isInvertibleSheaf hL
  let bo {U} := @Scheme.basicOpen X U; let bl {U} := @Scheme.basicOpen_le X U
  obtain ⟨n, ι, _, _, ⟨eM⟩⟩ := hM; let D := (serreCocycle k n).pullback ι
  let V (b) := ι ⁻¹ᵁ projChart k n b; have hV (b) : IsAffineOpen (V b) := by
    have _ : IsOpenImmersion (projChartPolyι k n b) := isOpenImmersion_projChartPolyι k n b
    exact (show IsAffineOpen (projChart k n b) from
      opensRange_projChartPolyι k n b ▸ isAffineOpen_opensRange _).preimage ι
  let z (a b) : Γ(X, V b) := ι.app _ (projRatioSec k n a b le_rfl)
  have hzm (a b c) {W : X.Opens} (hb : W ≤ V b) (hc : W ≤ V c) :
      xRes hb (z a b) = xRes hc (z a c) * xRes hb (z c b) := by
    have hr {x y} (h : projChart k n b ⊓ projChart k n c ≤ projChart k n y) (hy : W ≤ V y) :
        xRes hy (z x y) = xRes (le_inf hb hc) (ι.app _ (projRatioSec k n x y h)) := by
      dsimp only [z]; rw [← projRatioSec_res k n _ _ le_rfl h, ← appNat ι h]
      exact (xRes_comp _ _ _).symm
    exact (hr inf_le_left hb).trans ((congrArg (xRes (le_inf hb hc))
      ((congrArg (ι.app _).hom (projRatioSec_mul k n a c b inf_le_right inf_le_left).symm).trans
        ((ι.app _).hom.map_mul _ _))).trans (((xRes _).map_mul _ _).trans
      (congrArg₂ (· * ·) (hr inf_le_right hc).symm (hr inf_le_left hb).symm)))
  have hext := chartExt C V hV z
    (fun a b => by dsimp only [z, V]; rw [← Scheme.preimage_basicOpen, ratioBasic]; rfl)
    (fun a => by dsimp only [z]; rw [projRatioSec_self, map_one]) fun a b c => hzm a b c
  choose ka fa ia hlea hcova using fun a => affTrivCov C (hV a)
  choose Na ta hta using fun a r => awaySurj C (hV a) (fa a r) (C.trivSec (ia a r) (hlea a r) 1)
  let qr (a r) := (hext a (ta a r)).choose
  refine ⟨Finset.univ.sup fun a => Finset.univ.sup (qr a), fun q hq => ?_⟩
  let CD := C.mul (D.pow q); let Idx := Σ a, Fin (ka a); let eF := Fintype.equivFin Idx
  have hsec (p : Idx) := (hext p.1 (ta p.1 p.2)).choose_spec q
    ((Finset.le_sup (f := qr p.1) (Finset.mem_univ p.2)).trans ((Finset.le_sup
      (f := fun a => Finset.univ.sup (qr a)) (Finset.mem_univ p.1)).trans hq))
  let s (l : Fin (Fintype.card Idx)) (ib) : Γ(X, CD.U ib) :=
    xRes (le_inf inf_le_right inf_le_left) (((hsec (eF.symm l)).choose ib.2.down).1 ib.1)
  refine isFinitelyGloballyGenerated_of_iso ((C.tensorIso (D.pow q)).symm ≪≫
    tensorSheafCongr eL.symm ((D.tensorPowerIso q).symm ≪≫ tensorPowerCongr
      (serrePbIso k ι ≪≫ eM) q))
    (CD.isFinitelyGloballyGenerated_iff.mpr ⟨_, s, fun l ib ib' => ?_, fun ib x hx => ?_⟩)
  · let u := (hsec (eF.symm l)).choose
    have hDg : (D.g ib.2 ib'.2).val =
        xRes (inf_le_left : V ib.2.down ⊓ V ib'.2.down ≤ _) (z ib'.2.down ib.2.down) :=
      ((appNat ι inf_le_left _).trans (congrArg _ (projRatioSec_res ..))).symm
    have hub := congrArg (xRes (le_inf (inf_le_inf inf_le_right inf_le_right)
      (inf_le_right.trans inf_le_left) :
      CD.U ib ⊓ CD.U ib' ≤ (D.U ib.2 ⊓ D.U ib'.2) ⊓ C.U ib'.1))
      ((hsec (eF.symm l)).choose_spec.2 ib.2.down ib'.2.down ib'.1)
    have hub' : xRes (le_inf (inf_le_left.trans inf_le_right)
        (inf_le_right.trans inf_le_left) : CD.U ib ⊓ CD.U ib' ≤ _) ((u ib.2.down).1 ib'.1) =
        xRes (inf_le_left.trans inf_le_right) (z ib'.2.down ib.2.down) ^ q *
        xRes (le_inf (inf_le_right.trans inf_le_right) (inf_le_right.trans inf_le_left))
          ((u ib'.2.down).1 ib'.1) :=
      (xRes_comp _ _ _).symm.trans (hub.trans (((xRes _).map_mul _ _).trans
        (congrArg₂ (· * ·) (((xRes _).map_pow _ q).trans (congrArg (· ^ q) (xRes_comp _ _ _)))
          (xRes_comp _ _ _))))
    refine (xRes_comp _ _ _).trans ((C.isSec_le (u ib.2.down).2 (inf_le_left.trans inf_le_right)
      (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)).trans
        ((congrArg _ hub').trans ?_))
    rw [show (CD.g ib ib').val = xRes (inf_le_inf inf_le_left inf_le_left) (C.g ib.1 ib'.1).val *
        xRes (inf_le_left.trans inf_le_right) (z ib'.2.down ib.2.down) ^ q from
      congrArg (_ * ·) ((congrArg (fun w => xRes _ (w ^ q)) hDg).trans
        (((xRes _).map_pow _ q).trans (congrArg (· ^ q) (xRes_comp _ _ _)))),
      show xRes inf_le_right (s l ib') = _ from xRes_comp _ _ _]
    exact (mul_assoc _ _ _).symm
  · let a := ib.2.down; obtain ⟨r, hr⟩ := Opens.mem_iSup.mp
      (show x ∈ ⨆ r, bo (fa a r) from (hcova a).symm ▸ hx.2)
    let p : Idx := ⟨a, r⟩; refine ⟨eF p, ?_⟩
    have hu : IsUnit (xRes (le_inf (bl (fa a r)) (hlea a r))
        (((hsec p).choose a).1 (ia a r))) := by
      rw [(hsec p).choose_spec.1]
      have h1 := congrArg (xRes (le_inf le_rfl (hlea a r) : bo (fa a r) ≤ _)) (hta a r (ia a r))
      simp only [CocycleData.trivSec, C.diag, map_mul, map_pow, xRes_comp] at h1
      change xRes _ ((ta a r).1 (ia a r)) = xRes _ (fa a r) ^ Na a r * (xRes _ 1 * xRes _ 1) at h1
      rw [map_one, map_one, mul_one, mul_one] at h1; rw [h1]
      have _ := (hV a).isLocalization_basicOpen (fa a r)
      exact (IsLocalization.map_units Γ(X, bo (fa a r))
        (⟨fa a r, 1, pow_one _⟩ : Submonoid.powers (fa a r))).pow _
    have hleW : bo (fa a r) ⊓ C.U ib.1 ≤ CD.U ib :=
      le_inf inf_le_right (inf_le_left.trans (bl (fa a r)))
    have huW : IsUnit (xRes hleW (s (eF p) ib)) := by
      have hs1 : s (eF p) ib = xRes (le_inf inf_le_right inf_le_left)
          (((hsec p).choose a).1 ib.1) := by dsimp only [s]; rw [eF.symm_apply_apply]; rfl
      have hs2 : xRes hleW (s (eF p) ib) =
          xRes (le_inf inf_le_right (inf_le_left.trans (hlea a r))) (C.g ib.1 (ia a r)).val *
          xRes (inf_le_left : bo (fa a r) ⊓ C.U ib.1 ≤ _)
            (xRes (le_inf (bl (fa a r)) (hlea a r)) (((hsec p).choose a).1 (ia a r))) :=
        (congrArg (xRes hleW) hs1).trans ((xRes_comp _ _ _).trans
          ((C.isSec_le ((hsec p).choose a).2 (inf_le_left.trans (bl (fa a r))) inf_le_right
            (inf_le_left.trans (hlea a r))).trans (congrArg (_ * ·) (xRes_comp _ _ _).symm)))
      rw [hs2]; exact ((C.g ib.1 (ia a r)).isUnit.map (xRes _)).mul (hu.map (xRes _))
    have hm : x ∈ X.basicOpen (xRes hleW (s (eF p) ib)) := by
      rw [basicOpen_eq_of_isUnit huW]; exact ⟨hr, hx.1⟩
    rw [xRes_apply, X.basicOpen_res] at hm; exact hm.2
private theorem existsVaCond (k : Type u) [CommRing k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    {L : X.Modules} (hL : IsAmpleOver k p L) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ m, c ≤ m → IsVeryAmpleOver k p (tensorPower L m) := by
  obtain ⟨m₀, hm₀, hv₀⟩ := hL.2
  choose qf hqf using fun r : Fin m₀ =>
    existsFggThresh k p (isInvertibleSheaf_tensorPower hL.1 r.1) hv₀
  let Q : ℕ := Finset.univ.sup qf
  refine ⟨(Q + 1) * m₀, Nat.mul_pos (Nat.succ_pos Q) hm₀, fun m hm => ?_⟩
  let r : Fin m₀ := ⟨m % m₀, Nat.mod_lt m hm₀⟩; let q := m / m₀ - 1
  have : Q + 1 ≤ m / m₀ := (Nat.le_div_iff_mul_le hm₀).mpr hm
  have hmd : r.1 + m₀ * q + m₀ = m := by
    have : m₀ * q + m₀ = m₀ * (m / m₀) := by
      rw [← Nat.mul_succ]; exact congrArg (m₀ * ·) (by dsimp only [q]; omega)
    have := Nat.mod_add_div m m₀; dsimp only [r]; omega
  exact isVeryAmpleOver_of_iso
    ((tensorPowerAddIso hL.1 _ m₀).symm ≪≫ eqToIso (congrArg (tensorPower L) hmd))
    (vaTensorFgg k p (isInvertibleSheaf_tensorPower hL.1 _) (isFinitelyGloballyGenerated_of_iso
      (tensorSheafCongr (Iso.refl _) (tensorPowerMulIso hL.1 m₀ q) ≪≫
        (tensorPowerAddIso hL.1 r.1 _).symm) (hqf r q
          (by have := Finset.le_sup (f := qf) (Finset.mem_univ r); omega))) hv₀)
end

open AlgebraicGeometry CategoryTheory in
/-- For any commutative ring `k`, `k`-scheme `p : X -> Spec k`, and `p`-ample invertible sheaf `L`,
`veryAmpleSemigroup k p L` is a numerical semigroup. -/
theorem isNumericalSemigroup_veryAmpleSemigroup (k : Type u) [CommRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) {L : X.Modules} (hL : IsAmpleOver k p L) :
    IsNumericalSemigroup (veryAmpleSemigroup k p L) :=
  ⟨Or.inl rfl, fun a ha b hb => by
    rcases ha with rfl | ⟨ha, va⟩
    · simpa only [zero_add] using hb
    · rcases hb with rfl | ⟨_, vb⟩
      · exact Or.inr ⟨ha, by simpa only [add_zero] using va⟩
      · exact Or.inr ⟨Nat.add_pos_left ha b, isVeryAmpleOver_of_iso
          (tensorPowerAddIso hL.1 a b).symm (vaTensor k p va vb)⟩,
   let ⟨c, _, hc⟩ := existsVaCond k p hL
   (Set.finite_lt_nat c).subset fun m hm => Nat.lt_of_not_ge fun hcm => hm
    ((Nat.eq_zero_or_pos m).elim Or.inl fun h => Or.inr ⟨h, hc m hcm⟩)⟩

open AlgebraicGeometry CategoryTheory in
/-- For any commutative ring `k` and invertible sheaf `L`, the very ample semigroup is contained in
the finitely globally generated semigroup. -/
theorem veryAmpleSemigroup_subset_globallyGeneratedSemigroup (k : Type u) [CommRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) (L : X.Modules) :
    veryAmpleSemigroup k p L ⊆ globallyGeneratedSemigroup L := fun _ h =>
  h.imp id fun ⟨hm, hv⟩ => ⟨hm, isFinitelyGloballyGenerated_of_isVeryAmpleOver hv⟩

open AlgebraicGeometry CategoryTheory in
/-- For any commutative ring `k` and `p`-ample invertible sheaf `L`, `globallyGeneratedSemigroup L`
is a numerical semigroup. -/
theorem isNumericalSemigroup_globallyGeneratedSemigroup (k : Type u) [CommRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) {L : X.Modules} (hL : IsAmpleOver k p L) :
    IsNumericalSemigroup (globallyGeneratedSemigroup L) :=
  ⟨Or.inl rfl, fun a ha b hb => by
    rcases ha with rfl | ⟨ha, ga⟩
    · simpa only [zero_add] using hb
    · rcases hb with rfl | ⟨_, gb⟩
      · exact Or.inr ⟨ha, by simpa only [add_zero] using ga⟩
      · exact Or.inr ⟨Nat.add_pos_left ha b, isFinitelyGloballyGenerated_of_iso
          (tensorPowerAddIso hL.1 a b).symm (fggTensor (isInvertibleSheaf_tensorPower hL.1 a)
            (isInvertibleSheaf_tensorPower hL.1 b) ga gb)⟩,
   (isNumericalSemigroup_veryAmpleSemigroup k p hL).2.2.subset
    (Set.compl_subset_compl.mpr (veryAmpleSemigroup_subset_globallyGeneratedSemigroup k p L))⟩

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace in
/-- Over a nonempty scheme `X`, `globallyGeneratedSemigroup L <= effectiveSemigroup L` for every
invertible sheaf `L`. -/
theorem globallyGeneratedSemigroup_subset_effectiveSemigroup {X : Scheme.{u}} [Nonempty X]
    {L : X.Modules} (hL : IsInvertibleSheaf L) :
    globallyGeneratedSemigroup L ⊆ effectiveSemigroup L := by
  rintro m (rfl | ⟨hm, hgg⟩)
  · exact Or.inl rfl
  · obtain ⟨C, ⟨e⟩⟩ := exists_cocycleData_of_isInvertibleSheaf (isInvertibleSheaf_tensorPower hL m)
    obtain ⟨_, s, hs, hcov⟩ :=
      C.isFinitelyGloballyGenerated_iff.mp (isFinitelyGloballyGenerated_of_iso e hgg)
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ i, C.U i from C.cover.symm ▸ trivial)
    obtain ⟨l, hl⟩ := hcov i x hi
    let w := (C.mkGlobalSection (s l) (hs l)).val.app (op ⊤) (1 : X.ringCatSheaf.obj.obj (op ⊤))
    refine Or.inr ⟨hm, e.inv.val.app (op ⊤) w, fun h0 => ?_⟩
    have hw : (show C.secSubgroup ⊤ from w) = 0 :=
      (ConcreteCategory.congr_hom (congrArg (fun g => g.val.app (op ⊤)) e.inv_hom_id) w).symm.trans
        ((congrArg (e.hom.val.app (op ⊤)) h0).trans (map_zero _))
    have h1 := congrFun (congrArg Subtype.val hw) i
    change xRes (inf_le_left : ⊤ ⊓ C.U i ≤ ⊤) (1 : Γ(X, ⊤)) *
      xRes (inf_le_inf_right (C.U i) le_top) (xRes inf_le_right (s l i)) = 0 at h1
    rw [map_one, one_mul, xRes_comp] at h1
    have hs0 : s l i = 0 := by
      simpa only [map_zero, xRes_comp, xRes_id] using
        (congrArg (xRes (le_inf le_top le_rfl : C.U i ≤ ⊤ ⊓ C.U i)) h1)
    rw [hs0, X.basicOpen_zero] at hl
    exact hl

open AlgebraicGeometry CategoryTheory in
/-- Any scheme carrying a `p`-ample invertible sheaf over `Spec k` is proper over `Spec k`. -/
theorem isProper_of_isAmpleOver (k : Type u) [CommRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) {L : X.Modules} (hL : IsAmpleOver k p L) :
    IsProper p := by
  obtain ⟨_, _, n, ι, hιp, _, _⟩ := hL.2; have _ := isProper_projectiveSpaceToSpec k n
  exact hιp ▸ MorphismProperty.comp_mem @IsProper ι _ inferInstance inferInstance

/-- The Serre twisting sheaf `O(1)` on `P^n_k` has very ample semigroup equal to all of `N`. -/
theorem veryAmpleSemigroup_projectiveSpace (k : Type u) [CommRing k] (n : ℕ) :
    veryAmpleSemigroup k (projectiveSpaceToSpec k n) (serreTwistOne k n) = Set.univ :=
  Set.eq_univ_of_forall fun m => by
    have hv := isVeryAmpleOver_serreTwistOne k n; have hi := isInvertibleSheaf_serreTwistOne k n
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rcases m with _ | m
      · exact Or.inr ⟨Nat.one_pos, isVeryAmpleOver_of_iso (tensorPowerOneIso hi).symm hv⟩
      · exact Or.inr ⟨Nat.succ_pos _, isVeryAmpleOver_of_iso
          (tensorSheafCongr (CategoryTheory.Iso.refl _) (tensorPowerOneIso hi).symm ≪≫
            (tensorPowerAddIso hi (m + 1) 1).symm)
          (vaTensor k _ (ih.resolve_left (Nat.succ_ne_zero m)).2 hv)⟩

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
private noncomputable def discUnitIso {X : Scheme.{u}} [DiscreteTopology X] {L : X.Modules}
    (hL : IsInvertibleSheaf L) : L ≅ SheafOfModules.unit X.ringCatSheaf := by
  let U (x : X) : X.Opens := ⟨{x}, isOpen_discrete {x}⟩
  have hcov : (⨆ x, U x) = ⊤ := top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ⟨x, rfl⟩
  let hC := exists_cocycleData_of_isInvertibleSheaf hL
  let C := hC.choose; let eC : L ≅ C.sheaf := Classical.choice hC.choose_spec
  clear_value eC; clear_value C
  choose fi hfi using fun x : X =>
    Opens.mem_iSup.mp (show x ∈ ⨆ i, C.U i from C.cover.symm ▸ trivial)
  have hle (x) : U x ≤ C.U (fi x) := fun _ hz => (show _ = x from hz) ▸ hfi x
  let C' : CocycleData X X :=
    { U := U, cover := hcov
      g := fun x y => (C.g (fi x) (fi y)).map
        (RingHom.toMonoidHom (xRes (inf_le_inf (hle x) (hle y))))
      diag := fun _ => Units.ext (by change xRes _ (C.g _ _).val = 1; rw [C.diag]; exact xRes_one _)
      cocycle := fun x y z => by
        change xRes _ (xRes _ (C.g _ _).val) * xRes _ (xRes _ (C.g _ _).val) =
          xRes _ (xRes _ (C.g _ _).val)
        simpa only [map_mul, xRes_comp] using congrArg
          (xRes (inf_le_inf (inf_le_inf (hle x) (hle y)) (hle z)))
          (C.cocycle (fi x) (fi y) (fi z)) }
  exact eC ≪≫ (C'.refineIso C fi hle fun _ _ => rfl).symm ≪≫
    C'.refineIso (CocycleData.unit X X U hcov) id (fun _ => le_rfl) (fun x y => by
      by_cases h : x = y
      · subst h; change (C'.g x x).val = xRes le_rfl (1 : _); rw [C'.diag, map_one]; rfl
      · have hb : U x ⊓ U y = ⊥ := Opens.ext (Set.ext fun _ =>
          ⟨fun ⟨a, b⟩ => h (a.symm.trans b), False.elim⟩)
        exact (show Subsingleton Γ(X, U x ⊓ U y) from hb ▸ subBot X).elim _ _) ≪≫
    CocycleData.unitIso U hcov
private noncomputable def secPullIso {k : Type u} [Field k] {P X Y : Scheme.{u}}
    (pX : X ⟶ Spec (.of k)) (j : X ⟶ P) (prX : P ⟶ X) (prY : P ⟶ Y) (σ : Spec (.of k) ⟶ Y)
    (hjX : j ≫ prX = 𝟙 X) (hjY : j ≫ prY = pX ≫ σ) (LX : X.Modules) {LY : Y.Modules}
    (hLY : IsInvertibleSheaf LY) :=
  (pbEq j prX hjX LX ≪≫ (Scheme.Modules.pullbackId (X := X)).app LX,
   pbEq j prY hjY LY ≪≫ (Scheme.Modules.pullbackComp pX σ).symm.app LY ≪≫
    (Scheme.Modules.pullback pX).mapIso (discUnitIso (invPull σ hLY)) ≪≫ pullbackUnitIso pX)
private theorem vaOfSec (k : Type u) [CommRing k] {P X : Scheme.{u}} {pP : P ⟶ Spec (.of k)}
    {pX : X ⟶ Spec (.of k)} {B : P.Modules} {L : X.Modules} {m : ℕ} (hB : IsInvertibleSheaf B)
    (hv : IsVeryAmpleOver k pP (tensorPower B m)) (j : X ⟶ P) (pr : P ⟶ X) [IsSeparated pr]
    (hj : j ≫ pr = 𝟙 X) (hjp : j ≫ pP = pX) (e : (Scheme.Modules.pullback j).obj B ≅ L) :
    IsVeryAmpleOver k pX (tensorPower L m) := by
  have _ : IsClosedImmersion (j ≫ pr) := hj.symm ▸ inferInstance
  have _ := IsClosedImmersion.of_comp j pr; obtain ⟨n, ι, hιp, _, ⟨eι⟩⟩ := hv
  exact isVeryAmpleOver_of_iso (pullbackTensorPowerIso j hB m ≪≫ tensorPowerCongr e m)
    ⟨n, j ≫ ι, by rw [Category.assoc, hιp, hjp], inferInstance,
      ⟨((Scheme.Modules.pullbackComp j ι).app _).symm ≪≫ (Scheme.Modules.pullback j).mapIso eι⟩⟩
private theorem ciPullMapL {S X₁ X₂ Y₁ : Scheme.{u}} {p₁ : X₁ ⟶ S} (p₂ : X₂ ⟶ S) {q₁ : Y₁ ⟶ S}
    (ι : X₁ ⟶ Y₁) [IsClosedImmersion ι] (hι : ι ≫ q₁ = p₁) :
    IsClosedImmersion (pullback.map p₁ p₂ q₁ p₂ ι (𝟙 X₂) (𝟙 S) ((Category.comp_id _).trans hι.symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  let e := pullback.congrHom hι.symm (rfl : p₂ = p₂) ≪≫ (pullbackRightPullbackFstIso q₁ p₂ ι).symm
  suffices h : pullback.map p₁ p₂ q₁ p₂ ι (𝟙 X₂) (𝟙 S) _ _ =
      e.hom ≫ pullback.snd ι (pullback.fst q₁ p₂) by
    rw [h]; exact IsClosedImmersion.comp e.hom _
  apply pullback.hom_ext <;> dsimp only [e, Iso.trans_hom, Iso.symm_hom]
  · rw [pullback.lift_fst, Category.assoc, Category.assoc, ← pullback.condition,
      pullbackRightPullbackFstIso_inv_fst_assoc, pullback.congrHom_hom, pullback.lift_fst_assoc,
      Category.comp_id]
  · rw [pullback.lift_snd, Category.comp_id, Category.assoc, Category.assoc,
      pullbackRightPullbackFstIso_inv_snd_snd, pullback.congrHom_hom, pullback.lift_snd,
      Category.comp_id]
end

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits in
/-- Product-intersection formula: over a field `k`, for separated `k`-schemes `(X_1, L_1)` and
`(X_2, L_2)` with `k`-rational sections and invertible sheaves, the external tensor product `L_1
\boxtimes L_2` on `X_1 x_k X_2` has very ample semigroup equal to the intersection of
`veryAmpleSemigroup k p_1 L_1` and `veryAmpleSemigroup k p_2 L_2`. -/
theorem veryAmpleSemigroup_fiberProduct_eq_inter (k : Type u) [Field k]
    {X₁ X₂ : Scheme.{u}} (p₁ : X₁ ⟶ Spec (.of k)) (p₂ : X₂ ⟶ Spec (.of k))
    [IsSeparated p₁] [IsSeparated p₂]
    (σ₁ : Spec (.of k) ⟶ X₁) (hσ₁ : σ₁ ≫ p₁ = 𝟙 (Spec (.of k)))
    (σ₂ : Spec (.of k) ⟶ X₂) (hσ₂ : σ₂ ≫ p₂ = 𝟙 (Spec (.of k)))
    {L₁ : X₁.Modules} {L₂ : X₂.Modules}
    (hL₁ : IsInvertibleSheaf L₁) (hL₂ : IsInvertibleSheaf L₂) :
    veryAmpleSemigroup k (Limits.pullback.fst p₁ p₂ ≫ p₁)
      (tensorSheaf ((Scheme.Modules.pullback (Limits.pullback.fst p₁ p₂)).obj L₁)
        ((Scheme.Modules.pullback (Limits.pullback.snd p₁ p₂)).obj L₂)) =
      veryAmpleSemigroup k p₁ L₁ ∩ veryAmpleSemigroup k p₂ L₂ := by
  let fst := pullback.fst p₁ p₂; let snd := pullback.snd p₁ p₂
  let pb {A B : Scheme.{u}} (f : A ⟶ B) := Scheme.Modules.pullback f
  let M₁ := (pb fst).obj L₁; let M₂ := (pb snd).obj L₂
  have hM₁ := invPull fst hL₁; have hM₂ := invPull snd hL₂
  have hM := isInvertibleSheaf_tensorSheaf hM₁ hM₂
  ext m; refine ⟨?_, fun ⟨h1, h2⟩ => ?_⟩
  · rintro (rfl | ⟨hm, hv⟩)
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · refine ⟨Or.inr ⟨hm, ?_⟩, Or.inr ⟨hm, ?_⟩⟩
      · let j := pullback.lift (f := p₁) (g := p₂) (𝟙 X₁) (p₁ ≫ σ₂)
          (by rw [Category.id_comp, Category.assoc, hσ₂, Category.comp_id])
        let ep := secPullIso p₁ j fst snd σ₂ (pullback.lift_fst _ _ _)
          (pullback.lift_snd _ _ _) L₁ hL₂
        exact vaOfSec k hM hv j fst (pullback.lift_fst _ _ _)
          (by change j ≫ fst ≫ p₁ = p₁; rw [← Category.assoc, pullback.lift_fst, Category.id_comp])
          (pullbackTensorIso j hM₁ hM₂ ≪≫ tensorSheafCongr ep.1 ep.2 ≪≫ unitRightIso hL₁)
      · let j := pullback.lift (f := p₁) (g := p₂) (p₂ ≫ σ₁) (𝟙 X₂)
          (by rw [Category.id_comp, Category.assoc, hσ₁, Category.comp_id])
        let ep := secPullIso p₂ j snd fst σ₁ (pullback.lift_snd _ _ _)
          (pullback.lift_fst _ _ _) L₂ hL₁
        exact vaOfSec k hM hv j snd (pullback.lift_snd _ _ _) (by
          change j ≫ fst ≫ p₁ = p₂; rw [pullback.condition, ← Category.assoc,
            pullback.lift_snd, Category.id_comp])
          (pullbackTensorIso j hM₁ hM₂ ≪≫ tensorSheafCongr ep.2 ep.1 ≪≫ tensorSheafUnitLeftIso hL₂)
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Or.inl rfl
    · obtain ⟨_, n₁, ι₁, hι₁, _, ⟨e₁⟩⟩ := h1.resolve_left (Nat.ne_of_gt hm)
      obtain ⟨_, n₂, ι₂, hι₂, _, ⟨e₂⟩⟩ := h2.resolve_left (Nat.ne_of_gt hm)
      obtain ⟨σ, _, hσp, ⟨eσ⟩⟩ := existsSegre k n₁ n₂
      let Q₁ := projectiveSpaceToSpec k n₁; let Q₂ := projectiveSpaceToSpec k n₂
      have ci {A B : Scheme.{u}} {f g : A ⟶ B} (e : g = f) : f ≫ 𝟙 B = g :=
        (Category.comp_id f).trans e.symm
      let M := pullback.map p₁ p₂ Q₁ Q₂ ι₁ ι₂ (𝟙 _) (ci hι₁) (ci hι₂)
      let MA := pullback.map p₁ p₂ Q₁ p₂ ι₁ (𝟙 X₂) (𝟙 _) (ci hι₁) (ci (Category.id_comp _))
      let MB := pullback.map Q₁ p₂ Q₁ Q₂ (𝟙 _) ι₂ (𝟙 _) (ci (Category.id_comp _)) (ci hι₂)
      let MB' := pullback.map p₂ Q₁ Q₂ Q₁ ι₂ (𝟙 _) (𝟙 _) (ci hι₂) (ci (Category.id_comp _))
      have _ : IsClosedImmersion MA := ciPullMapL p₂ ι₁ hι₁
      have _ : IsClosedImmersion MB' := ciPullMapL Q₁ ι₂ hι₂; have _ : IsClosedImmersion MB := by
        rw [show MB = (pullbackSymmetry Q₁ p₂).hom ≫ MB' ≫
            (pullbackSymmetry Q₂ Q₁).hom by
          apply pullback.hom_ext
          · dsimp only [MB, MB']; rw [pullback.lift_fst, Category.comp_id, Category.assoc,
              Category.assoc, pullbackSymmetry_hom_comp_fst, pullback.lift_snd,
              Category.comp_id, pullbackSymmetry_hom_comp_snd]
          · dsimp only [MB, MB']; rw [pullback.lift_snd, Category.assoc, Category.assoc,
              pullbackSymmetry_hom_comp_snd, pullback.lift_fst,
              pullbackSymmetry_hom_comp_fst_assoc]]; infer_instance
      have _ : IsClosedImmersion M := by
        rw [show M = MA ≫ MB by
          apply pullback.hom_ext
          · simp only [M, MA, MB, Category.assoc, pullback.lift_fst, Category.comp_id]
          · simp only [M, MA, MB, Category.assoc, pullback.lift_snd,
              pullback.lift_snd_assoc, Category.id_comp]]; infer_instance
      obtain ⟨C₁, ⟨c₁⟩⟩ := exists_cocycleData_of_isInvertibleSheaf hM₁
      obtain ⟨C₂, ⟨c₂⟩⟩ := exists_cocycleData_of_isInvertibleSheaf hM₂
      let ep := tensorPowerCongr (tensorSheafCongr c₁ c₂ ≪≫ C₁.tensorIso C₂) m ≪≫
        (C₁.mul C₂).tensorPowerIso m ≪≫
        ((C₁.mul C₂).pow m).refineIso ((C₁.pow m).mul (C₂.pow m)) id (fun _ => le_rfl)
          (fun f f' => by
            change (xRes _ (C₁.g f.1 f'.1).val * xRes _ (C₂.g f.2 f'.2).val) ^ m = xRes le_rfl _
            exact (_root_.mul_pow _ _ m).trans ((congrArg₂ (· * ·) ((xRes _).map_pow _ m).symm
              ((xRes _).map_pow _ m).symm).trans (xRes_id _).symm)) ≪≫
        ((C₁.pow m).tensorIso (C₂.pow m)).symm ≪≫
        tensorSheafCongr ((C₁.tensorPowerIso m).symm ≪≫ tensorPowerCongr c₁.symm m)
          ((C₂.tensorPowerIso m).symm ≪≫ tensorPowerCongr c₂.symm m)
      let mk {Y : Scheme.{u}} {d} (prQ : pullback Q₁ Q₂ ⟶ projectiveSpace k d)
          (pr : pullback p₁ p₂ ⟶ Y) (ι : Y ⟶ projectiveSpace k d)
          (h : M ≫ prQ = pr ≫ ι) {L : Y.Modules} (hL : IsInvertibleSheaf L)
          (e : (pb ι).obj (serreTwistOne k d) ≅ tensorPower L m) :=
        pbEq M prQ h (serreTwistOne k d) ≪≫ (Scheme.Modules.pullbackComp pr ι).symm.app _ ≪≫
          (pb pr).mapIso e ≪≫ pullbackTensorPowerIso pr hL m
      exact Or.inr ⟨hm, (n₁ + 1) * (n₂ + 1) - 1, M ≫ σ, by
        rw [Category.assoc, hσp, ← Category.assoc, pullback.lift_fst, Category.assoc, hι₁],
        inferInstance, ⟨(Scheme.Modules.pullbackComp M σ).symm.app _ ≪≫ (pb M).mapIso eσ ≪≫
          pullbackTensorIso M (invPull _ (isInvertibleSheaf_serreTwistOne k n₁))
            (invPull _ (isInvertibleSheaf_serreTwistOne k n₂)) ≪≫
          tensorSheafCongr (mk _ fst ι₁ (pullback.lift_fst _ _ _) hL₁ e₁)
            (mk _ snd ι₂ (pullback.lift_snd _ _ _) hL₂ e₂) ≪≫ ep.symm⟩⟩

section
open AlgebraicGeometry CategoryTheory
private noncomputable def projectiveSpaceSection (k : Type u) [CommRing k] (d : ℕ) :
    Spec (.of k) ⟶ projectiveSpace k d :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (0 : {j : Fin (d + 1) // j ≠ 0} → k)).toRingHom) ≫
    projChartPolyι k d 0
private theorem projEvalToSpec (k : Type u) [CommRing k] {d : ℕ} (b : Fin (d + 1))
    (g : MvPolynomial {j : Fin (d + 1) // j ≠ b} k →+* k) (hg : ∀ r, g (MvPolynomial.C r) = r) :
    (Spec.map (CommRingCat.ofHom g) ≫ projChartPolyι k d b) ≫ projectiveSpaceToSpec k d =
      𝟙 (Spec (.of k)) := by
  rw [Category.assoc, projChartPolyι_toSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    show g.comp MvPolynomial.C = RingHom.id k from RingHom.ext hg, CommRingCat.ofHom_id,
    Spec.map_id]
private theorem projectiveSpaceSection_toSpec (k : Type u) [CommRing k] (d : ℕ) :
    projectiveSpaceSection k d ≫ projectiveSpaceToSpec k d = 𝟙 (Spec (.of k)) :=
  projEvalToSpec k 0 _ fun _ => by simp
end

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace in
/-- Higher-dimensional stabilization: for any integral proper `k`-scheme `(X, L)` over a field `k`
with a `k`-rational point and `p`-ample `L`, the product `(X x_k P^d_k, L \boxtimes O(1))` stays
integral, proper, and ample with the same very ample semigroup for every `d : N`. -/
theorem veryAmpleSemigroup_product_projectiveSpace (k : Type u) [Field k]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ p = 𝟙 (Spec (.of k)))
    {L : X.Modules} (hL : IsAmpleOver k p L) (d : ℕ) :
    let fst := Limits.pullback.fst p (projectiveSpaceToSpec k d)
    let snd := Limits.pullback.snd p (projectiveSpaceToSpec k d)
    let Ld := tensorSheaf ((Scheme.Modules.pullback fst).obj L)
      ((Scheme.Modules.pullback snd).obj (serreTwistOne k d))
    IsIntegral (Limits.pullback p (projectiveSpaceToSpec k d)) ∧ IsProper (fst ≫ p) ∧
      IsAmpleOver k (fst ≫ p) Ld ∧
      veryAmpleSemigroup k (fst ≫ p) Ld = veryAmpleSemigroup k p L := by
  intro fst snd Ld; let Q := projectiveSpaceToSpec k d
  let pC := projChart k d; let pI := projChartPolyι k d
  have _ := isProper_projectiveSpaceToSpec k d
  have hsem : veryAmpleSemigroup k (fst ≫ p) Ld = veryAmpleSemigroup k p L := by
    rw [veryAmpleSemigroup_fiberProduct_eq_inter k p Q σ hσ (projectiveSpaceSection k d)
      (projectiveSpaceSection_toSpec k d) hL.1 (isInvertibleSheaf_serreTwistOne k d),
      veryAmpleSemigroup_projectiveSpace k d, Set.inter_univ]
  obtain ⟨m₀, hm₀, hv₀⟩ := hL.2
  have hmi : m₀ ∈ veryAmpleSemigroup k (fst ≫ p) Ld := hsem.symm ▸ Or.inr ⟨hm₀, hv₀⟩
  have hamp : IsAmpleOver k (fst ≫ p) Ld := ⟨isInvertibleSheaf_tensorSheaf (invPull fst hL.1)
    (invPull snd (isInvertibleSheaf_serreTwistOne k d)), m₀, hm₀,
    (hmi.resolve_left (Nat.ne_of_gt hm₀)).2⟩
  refine ⟨?_, isProper_of_isAmpleOver k (fst ≫ p) hamp, hamp, hsem⟩
  have hfS {U : X.Opens} (hU : IsAffineOpen U) : hU.fromSpec ≫ p =
      Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫
        X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) := by
    rw [Spec.map_comp, Spec.map_comp, Category.assoc, ← show hU.fromSpec ≫ X.toSpecΓ =
      Spec.map (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) by rw [IsAffineOpen.fromSpec,
        Category.assoc, ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top, ← Category.assoc,
        ← hU.isoSpec_hom, Iso.inv_hom_id, Category.id_comp], Category.assoc,
      ← Scheme.toSpecΓ_naturality_assoc, AlgebraicGeometry.toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]
  let alg (U : X.Opens) : Algebra k Γ(X, U) :=
    ((X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp
      (p.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)).toAlgebra
  have memA (x : X) : ∃ a : X.affineOpens, x ∈ a.1 := Opens.mem_iSup.mp
    (show x ∈ ⨆ a : X.affineOpens, a.1 from (iSup_affineOpens_eq_top X).symm ▸ trivial)
  let Idx := {a : X.affineOpens // Nonempty a.1} × Fin (d + 1)
  let R (ab : Idx) : Type u := let _ := alg ab.1.1.1
    TensorProduct k Γ(X, ab.1.1.1) (MvPolynomial {j : Fin (d + 1) // j ≠ ab.2} k)
  let iCR (ab) : CommRing (R ab) := let _ := alg ab.1.1.1; inferInstance
  have iDm (ab) : @IsDomain (R ab) (iCR ab).toSemiring := by
    let _ := alg ab.1.1.1; have _ := ab.1.2
    exact (MvPolynomial.algebraTensorAlgEquiv k Γ(X, ab.1.1.1)).toRingEquiv.toMulEquiv.isDomain _
  have hψ (ab : Idx) : ∃ (ψ : Spec (@CommRingCat.of (R ab) (iCR ab)) ⟶ Limits.pullback p Q)
      (_ : IsOpenImmersion ψ),
      ψ.opensRange = (fst ⁻¹ᵁ ab.1.1.1) ⊓ (snd ⁻¹ᵁ pC ab.2) := by
    let _ := alg ab.1.1.1
    have _ : IsOpenImmersion (pI ab.2) := isOpenImmersion_projChartPolyι k d ab.2
    have _ := IsAffineOpen.isOpenImmersion_fromSpec ab.1.1.2
    obtain ⟨ψ, ho, hr, _, _⟩ := pullSpecOpen k (R₁ := Γ(X, ab.1.1.1))
      (R₂ := MvPolynomial {j : Fin (d + 1) // j ≠ ab.2} k) p Q ab.1.1.2.fromSpec
      (pI ab.2) (hfS ab.1.1.2) (projChartPolyι_toSpec k d ab.2)
    rw [ab.1.1.2.opensRange_fromSpec, opensRange_projChartPolyι] at hr; exact ⟨ψ, ho, hr⟩
  choose ψ hψo hψr using hψ
  have _ : Nonempty Idx :=
    let ⟨x⟩ := (inferInstance : Nonempty X); let ⟨a, ha⟩ := memA x; ⟨(⟨a, ⟨⟨x, ha⟩⟩⟩, 0)⟩
  let _ := iCR; have _ := iDm; have _ := hψo
  refine isIntegral_of_open_domain_cover R ψ (top_le_iff.mp fun z _ => by
    obtain ⟨a, ha⟩ := memA (fst z); obtain ⟨b, hb⟩ := Opens.mem_iSup.mp
      (show snd z ∈ ⨆ b, pC b from (iSup_projChart k d).symm ▸ trivial)
    exact Opens.mem_iSup.mpr ⟨(⟨a, ⟨⟨fst z, ha⟩⟩⟩, b), by rw [hψr]; exact ⟨ha, hb⟩⟩) fun ab cd => ?_
  rw [hψr, hψr]
  obtain ⟨x, _, hxa, hxc⟩ := PreirreducibleSpace.isPreirreducible_univ (ab.1.1.1 : Set X)
    (cd.1.1.1 : Set X) ab.1.1.1.isOpen cd.1.1.1.isOpen
    (let ⟨y⟩ := ab.1.2; ⟨y.1, trivial, y.2⟩) (let ⟨y⟩ := cd.1.2; ⟨y.1, trivial, y.2⟩)
  obtain ⟨U₀, hU₀, hx₀, hsub⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ab.1.1.1 ⊓ cd.1.1.1) ⟨hxa, hxc⟩
  have _ : Nonempty U₀ := ⟨⟨x, hx₀⟩⟩; let _ := alg U₀
  let ev := MvPolynomial.eval (fun _ : {j : Fin (d + 1) // j ≠ ab.2} => (1 : k))
  let gP := Spec.map (CommRingCat.ofHom ev) ≫ pI ab.2; have hgm (b pt) : gP pt ∈ pC b := by
    by_cases h : b = ab.2
    · rw [h]; dsimp only [pC]; rw [← opensRange_projChartPolyι k d ab.2]; exact ⟨_, rfl⟩
    · have ht : gP ⁻¹ᵁ pC ab.2 = ⊤ := top_le_iff.mp fun y _ => show gP y ∈ pC ab.2 by
        dsimp only [pC]; rw [← opensRange_projChartPolyι k d ab.2]; exact ⟨_, rfl⟩
      have h1 : gP.app (pC ab.2) (projRatioSec k d b ab.2 le_rfl) = 1 :=
        (ConcreteCategory.bijective_of_isIso (specOpenEqTopIso k ht).hom).1
          (((topIsoComp (pI ab.2) ev
            (by have _ := isOpenImmersion_projChartPolyι k d ab.2
                exact preTop _ (le_of_eq (opensRange_projChartPolyι k d ab.2))) ht _).trans
              (congrArg ev (projChartPolyι_app_ratio k d ab.2 ⟨b, h⟩))).trans
            ((MvPolynomial.eval_X _).trans (map_one _).symm))
      have hb : gP pt ∈ (projectiveSpace k d).basicOpen (projRatioSec k d b ab.2 le_rfl) := by
        change pt ∈ (gP ⁻¹ᵁ (projectiveSpace k d).basicOpen _)
        rw [Scheme.preimage_basicOpen, h1, basicOpen_eq_of_isUnit isUnit_one]; exact ht ▸ trivial
      rw [ratioBasic] at hb; exact hb.2
  obtain ⟨pt₀⟩ := (PrimeSpectrum.instNonemptyOfNontrivial : Nonempty (Spec Γ(X, U₀)))
  let lp := Limits.pullback.lift (f := p) (g := Q) hU₀.fromSpec
    (Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U₀))) ≫ gP)
    (by dsimp only [gP, pI]; rw [hfS hU₀, Category.assoc, Category.assoc,
      projChartPolyι_toSpec k d ab.2, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]; congr 2; ext r; simp [ev]; rfl)
  have hf : fst (lp pt₀) ∈ U₀ := (SetLike.ext_iff.mp hU₀.opensRange_fromSpec _).mp
    ⟨pt₀, (by rw [Limits.pullback.lift_fst] : (lp ≫ fst) pt₀ = _).symm⟩
  have hs (b) : snd (lp pt₀) ∈ pC b := by
    change (lp ≫ snd) pt₀ ∈ _; rw [Limits.pullback.lift_snd]; exact hgm b _
  exact ⟨lp pt₀, ⟨(hsub hf).1, hs ab.2⟩, (hsub hf).2, hs cd.2⟩

open AlgebraicGeometry CategoryTheory in
/-- Dimension-zero rigidity: over any field `k`, for any nontrivial finite `k`-algebra `A` and any
invertible sheaf `L` on `Spec A`, `L` is ample over `Spec k` and `veryAmpleSemigroup k p L =
Set.univ`. -/
theorem veryAmpleSemigroup_spec_finite_eq_univ (k : Type u) [Field k]
    (A : Type u) [CommRing A] [Nontrivial A] [Algebra k A] [Module.Finite k A]
    {L : (Spec (.of A)).Modules} (hL : IsInvertibleSheaf L) :
    let p : Spec (.of A) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k A))
    IsAmpleOver k p L ∧ veryAmpleSemigroup k p L = Set.univ := by
  intro p; let X := Spec (.of A); let eA := Scheme.ΓSpecIso (.of A)
  have _ : IsArtinianRing A := isArtinian_of_tower k inferInstance; have _ : DiscreteTopology X :=
    PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero.mpr ⟨inferInstance, inferInstance⟩
  let eL := discUnitIso hL; obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := k) (M := A)
  let eF := S.equivFin; let pt : ULift.{u} PUnit := ⟨PUnit.unit⟩
  let C := CocycleData.unit X (ULift.{u} PUnit) (fun _ => ⊤) iSup_const
  let s (l : Fin (S.card + 1)) (_ : ULift.{u} PUnit) : Γ(X, ⊤) :=
    Fin.cases (eA.inv 1) (fun r => eA.inv (eF.symm r).1) l
  have hs (l i j) : xRes (inf_le_left : (⊤ : X.Opens) ⊓ ⊤ ≤ ⊤) (s l i) =
      (C.g i j).val * xRes inf_le_right (s l j) := (one_mul _).symm
  have hs0 (i) : s 0 i = 1 := map_one _
  have hcov (i) (x : X) (_ : x ∈ (⊤ : X.Opens)) : ∃ l, x ∈ X.basicOpen (s l i) :=
    ⟨0, by rw [hs0 pt, basicOpen_eq_of_isUnit isUnit_one]; trivial⟩
  have hso (l) : cocycleSecOpen C (s l) = X.basicOpen (s l pt) :=
    le_antisymm (iSup_le fun _ => le_rfl) (le_iSup (fun i => X.basicOpen (s l i)) pt)
  have hvu : IsVeryAmpleOver k p (SheafOfModules.unit X.ringCatSheaf) := by
    refine isVeryAmpleOver_of_iso (CocycleData.unitIso _ _) (isVeryAmpleOver_of_cocycleSections k p
      C s hs hcov (fun l => (hso l).symm ▸ (isAffineOpen_top X).basicOpen _) fun l => ?_)
    let f₀ := s l pt; have hW := hso l; have _ := (isAffineOpen_top X).isLocalization_basicOpen f₀
    have bl := X.basicOpen_le f₀; have hw := le_of_eq hW.symm
    let φ := cocycleChartRingHom k p C s hs l; let ψ := (xRes hw).comp φ
    let ρ := (xRes bl).comp eA.inv.hom; let u := xRes bl f₀
    let mC : k →+* MvPolynomial {m : Fin (S.card + 1) // m ≠ l} k := MvPolynomial.C
    have hCφ (r : k) : ψ (mC r) = ρ (algebraMap k A r) :=
      (congrArg (xRes _) (cocycleChartRingHom_C k p C s hs l r)).trans
        ((xRes_comp _ _ _).trans (congrArg (xRes _) (specMap_appTop_ΓSpecIso_inv _ r)))
    have hXφ (m : {m : Fin (S.card + 1) // m ≠ l}) :
        u * ψ (MvPolynomial.X m) = xRes bl (s m.1 pt) := by
      refine (congrArg (fun z => u * xRes hw z)
        (cocycleChartRingHom_X k p C s hs l m)).trans ?_
      let v := cocycleSecInvUnit C (s l) (hs l) pt
      have h1 := congrArg (· * v.val) (cocycleSecRatio_spec C (s l) (s m.1) (hs l) (hs m.1) pt)
      rw [mul_assoc, v.inv_val, mul_one, show v.val = xRes inf_le_right f₀ from
        IsUnit.unit_spec _] at h1
      exact ((congrArg₂ (· * ·) (xRes_comp _ _ f₀).symm (xRes_comp _ _ _).symm).trans
        ((xRes _).map_mul _ _).symm).trans ((congrArg (xRes (le_inf hw le_top))
          ((mul_comm _ _).trans h1)).trans (xRes_comp _ _ _))
    obtain ⟨⟨qi, hqi⟩, qf, hqf⟩ : (∃ qi, u * ψ qi = 1) ∧ ∃ qf, ψ qf = u := by
      by_cases hl0 : l = 0
      · have hu1 : u = 1 := by simp only [u, f₀, hl0, hs0, map_one]
        exact ⟨⟨1, by rw [hu1, map_one, mul_one]⟩, 1, by rw [hu1, map_one]⟩
      · let x₀ : MvPolynomial {m : Fin (S.card + 1) // m ≠ l} k := MvPolynomial.X ⟨0, Ne.symm hl0⟩
        have huu : u * ψ x₀ = 1 :=
          (hXφ ⟨0, Ne.symm hl0⟩).trans (by rw [hs0 pt]; exact map_one _)
        have hcn (m) : u ^ m * ψ x₀ ^ m = 1 := by rw [← mul_pow, huu, one_pow]
        obtain ⟨rl, hrl⟩ := Fin.eq_succ_of_ne_zero hl0; let b₀ : A := (eF.symm rl).1
        have hub : ρ b₀ = u :=
          congrArg (xRes _) (show eA.inv b₀ = f₀ by dsimp only [f₀, s, b₀]; rw [hrl]; rfl)
        obtain ⟨P, hPm, hPe⟩ := Algebra.IsIntegral.isIntegral (R := k) b₀; let d := P.natDegree
        have hd : 0 < d := Polynomial.natDegree_pos_of_monic_of_aeval_eq_zero hPm hPe
        have hPu : ∑ i ∈ Finset.range (d + 1), ψ (mC (P.coeff i)) * u ^ i = 0 := by
          have h := congrArg ρ (show ∑ i ∈ Finset.range (d + 1),
            algebraMap k A (P.coeff i) * b₀ ^ i = 0 by
              simpa only [Polynomial.eval₂_eq_sum_range, d] using hPe)
          simpa only [map_sum, map_mul, map_pow, map_zero, hub, hCφ] using h
        refine ⟨⟨x₀, huu⟩, -∑ i ∈ Finset.range d, mC (P.coeff i) * x₀ ^ (d - 1 - i), ?_⟩
        have hm := congrArg (· * ψ x₀ ^ (d - 1)) hPu
        rw [zero_mul, Finset.sum_range_succ, add_mul, Finset.sum_mul,
          show ψ (mC (P.coeff d)) * u ^ d * ψ x₀ ^ (d - 1) = u by
            rw [show P.coeff d = 1 from hPm.leadingCoeff, map_one, map_one, one_mul,
              show u ^ d = u * u ^ (d - 1) by conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ'],
              mul_assoc, hcn, mul_one],
          Finset.sum_congr rfl fun i hi => show ψ (mC (P.coeff i)) * u ^ i *
              ψ x₀ ^ (d - 1) = ψ (mC (P.coeff i)) * ψ x₀ ^ (d - 1 - i) by
            have := Finset.mem_range.mp hi
            rw [show ψ x₀ ^ (d - 1) = ψ x₀ ^ i * ψ x₀ ^ (d - 1 - i) by
              rw [← pow_add, Nat.add_sub_of_le (by omega)], mul_assoc, ← mul_assoc (u ^ i),
              hcn, one_mul]] at hm
        simpa only [map_neg, map_sum, map_mul, map_pow] using (eq_neg_of_add_eq_zero_right hm).symm
    have hAm (a : A) : ∃ q, ψ q = ρ a := Submodule.span_induction (fun b hb => by
        let r := eF ⟨b, hb⟩; have hsr : s r.succ pt = eA.inv b := by simp [s, r]
        by_cases hrl : r.succ = l
        · exact ⟨qf, hqf.trans
            (congrArg (xRes bl) ((congrArg (fun t => s t pt) hrl.symm).trans hsr))⟩
        · exact ⟨qf * MvPolynomial.X ⟨r.succ, hrl⟩, by rw [map_mul, hqf, hXφ, hsr]; rfl⟩)
      ⟨0, by simp⟩ (fun _ _ _ _ ⟨qx, hx⟩ ⟨qy, hy⟩ => ⟨qx + qy, by simp only [map_add, hx, hy]⟩)
      (fun r _ _ ⟨qx, hx⟩ => ⟨mC r * qx, by
        rw [map_mul, hCφ, hx, Algebra.smul_def, map_mul]⟩)
      (show a ∈ Submodule.span k (S : Set A) from hS ▸ Submodule.mem_top)
    intro y; obtain ⟨⟨a0, _, N, rfl⟩, ha0⟩ :=
      IsLocalization.surj (Submonoid.powers f₀) (xRes hw y)
    obtain ⟨qa, hqa⟩ := hAm (eA.hom a0); have hqa' : ψ qa = xRes bl a0 :=
      hqa.trans (congrArg (xRes _) (Iso.inv_hom_id_apply eA.symm a0))
    have ha0' : xRes hw y * xRes bl (f₀ ^ N) = xRes bl a0 := ha0
    exact ⟨qa * qi ^ N, by simpa only [ψ, RingHom.comp_apply, xRes_comp, xRes_id] using
      (congrArg (xRes (le_of_eq hW)) (show ψ (qa * qi ^ N) = xRes hw y by
        rw [map_mul, map_pow, hqa', ← ha0', map_pow, mul_assoc, ← mul_pow, hqi, one_pow, mul_one]))⟩
  have hva (m) (_ : 0 < m) : IsVeryAmpleOver k p (tensorPower L m) := isVeryAmpleOver_of_iso
    ((CocycleData.unitIso (fun _ : ULift.{u} PUnit => (⊤ : X.Opens)) iSup_const).symm ≪≫
      C.refineIso (C.pow m) id (fun _ => le_rfl)
        (fun _ _ => by change (1 : Γ(X, _)) = xRes _ ((1 : _) ^ m); simp) ≪≫
      (C.tensorPowerIso m).symm ≪≫ tensorPowerCongr (CocycleData.unitIso _ _ ≪≫ eL.symm) m) hvu
  exact ⟨⟨hL, 1, Nat.one_pos, hva 1 Nat.one_pos⟩, Set.eq_univ_of_forall fun m =>
    (Nat.eq_zero_or_pos m).elim Or.inl fun h => Or.inr ⟨h, hva m h⟩⟩

private def nsClose (G : Set ℕ) : Set ℕ := (AddSubmonoid.closure G : Set ℕ)
private theorem nsClose_zero (G : Set ℕ) : 0 ∈ nsClose G := (AddSubmonoid.closure G).zero_mem
private theorem nsClose_add {G : Set ℕ} {a b : ℕ} (ha : a ∈ nsClose G) (hb : b ∈ nsClose G) :
    a + b ∈ nsClose G := (AddSubmonoid.closure G).add_mem ha hb
private theorem nsClose_sub {G : Set ℕ} {g : ℕ} (hg : g ∈ G) : g ∈ nsClose G :=
  AddSubmonoid.subset_closure hg
private theorem ns_nsmul {S : Set ℕ} (hS : 0 ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S)) (k : ℕ)
    {a : ℕ} (ha : a ∈ S) : k * a ∈ S := by
  induction k with
  | zero => simpa using hS.1
  | succ k ih => rw [Nat.succ_mul]; exact hS.2 _ ih _ ha
private theorem nsMul {G : Set ℕ} (k : ℕ) {a : ℕ} (ha : a ∈ nsClose G) : k * a ∈ nsClose G :=
  ns_nsmul ⟨nsClose_zero G, fun _ x _ y => nsClose_add x y⟩ k ha
private theorem ns_sum {ι : Type*} {S : Set ℕ} (hS : 0 ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S))
    (I : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ I, f i ∈ S) : (∑ i ∈ I, f i) ∈ S :=
  Finset.sum_induction f (· ∈ S) (fun _ _ x y => hS.2 _ x _ y) hS.1 hf
private theorem ns_exists_conductor {S : Set ℕ} (hfin : Sᶜ.Finite) : ∃ C, ∀ n, C ≤ n → n ∈ S :=
  ⟨hfin.toFinset.sup id + 1, fun n _ => by
    by_contra h; have : n ≤ _ := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr h); omega⟩
private theorem ns_eq_univ_of_one_mem {S : Set ℕ} (h0 : 0 ∈ S)
    (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) (h1 : 1 ∈ S) : S = Set.univ :=
  Set.eq_univ_of_forall fun n => by simpa using ns_nsmul ⟨h0, hadd⟩ n h1
open Finset in
private theorem nsClose_finset_decomp (G : Finset ℕ) {x : ℕ} (hx : x ∈ nsClose (G : Set ℕ)) :
    ∃ u : ℕ → ℕ, x = ∑ g ∈ G, u g * g :=
  AddSubmonoid.closure_induction (motive := fun y _ => ∃ u : ℕ → ℕ, y = ∑ g ∈ G, u g * g)
    (fun g hg => ⟨fun t => if t = g then 1 else 0, by
      rw [← add_sum_erase G (fun t => (if t = g then 1 else 0) * t) (mem_coe.mp hg), if_pos rfl,
        one_mul,
        sum_eq_zero fun t ht => by simp [(mem_erase.mp ht).1], add_zero]⟩)
    ⟨0, by simp⟩ (fun _ _ _ _ ⟨u, hu⟩ ⟨w, hw⟩ => ⟨fun t => u t + w t, by
      simp only [hu, hw, Nat.add_mul, sum_add_distrib]⟩) hx
private theorem isNumericalSemigroup_of_coprime_pair {G : Set ℕ} {p : ℕ} (hp : 1 ≤ p)
    (hpG : p ∈ nsClose G) (hp1G : p + 1 ∈ nsClose G) :
    0 ∈ nsClose G ∧ (∀ a ∈ nsClose G, ∀ b ∈ nsClose G, a + b ∈ nsClose G) ∧ (nsClose G)ᶜ.Finite :=
  ⟨nsClose_zero G, fun _ x _ y => nsClose_add x y, (Set.finite_lt_nat (p * p)).subset fun n hn => by
    change n < p * p; by_contra; let q := n / p; let r := n % p
    have : r < p := Nat.mod_lt n (by omega); have hdm : p * q + r = n := Nat.div_add_mod n p
    have hrq : r ≤ q := Nat.le_of_not_lt fun _ => by nlinarith [show q + 1 ≤ p by omega]
    exact hn ((show n = (q - r) * p + r * (p + 1) by
      have hsub : (q - r) * p + r * p = q * p := by rw [← add_mul, Nat.sub_add_cancel hrq]
      linarith) ▸
      nsClose_add (nsMul (q - r) hpG) (nsMul r hp1G))⟩
private theorem ap_eq {a t N k s q e : ℕ} (h1 : a * t + k = a * N + (e + s)) (h2 : q + 4 ≤ a)
    (h3 : s ≤ q) (h4 : k ≤ q) (h5 : e ≤ 1) : t = N := by
  by_contra h; rcases lt_or_gt_of_ne h with h | h
  · have := Nat.mul_le_mul_left a (Nat.succ_le_of_lt h); rw [Nat.mul_succ] at this; omega
  · have := Nat.mul_le_mul_left a (Nat.succ_le_of_lt h); rw [Nat.mul_succ] at this; omega
private theorem ap_le {sq u1 u2 u3 s0 B M e w : ℕ} (h1 : e + sq * B = u1 + w + u3 * B + s0)
    (h2 : w ≤ u2 * B) (h3 : u1 + s0 ≤ 2 * M) (h4 : B = 2 * M + 2) : sq ≤ u2 + u3 :=
  Nat.le_of_not_lt fun hlt => by
    have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul, Nat.add_mul] at this; omega
open Finset in
private theorem aperyPinch_exists {S : Set ℕ} (h0 : 0 ∈ S) (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S)
    (hfin : Sᶜ.Finite) (h1 : 1 ∉ S) : ∃ (G : Finset ℕ) (a : ℕ), 0 < a ∧ (0 ∈ nsClose (G : Set ℕ) ∧
        (∀ x ∈ nsClose (G : Set ℕ), ∀ y ∈ nsClose (G : Set ℕ), x + y ∈ nsClose (G : Set ℕ)) ∧
        (nsClose (G : Set ℕ))ᶜ.Finite) ∧ (∀ t : ℕ, 0 < t → t ∈ S →
        a * t ∈ nsClose (G : Set ℕ) ∧ a * t - 1 ∈ nsClose (G : Set ℕ) ∧ ∀ g ∈ G, g ≤ a * t) ∧
      (∀ t : ℕ, t ∉ S → a * t ∉ nsClose (G : Set ℕ) ∧ a * t - 1 ∉ nsClose (G : Set ℕ)) := by
  obtain ⟨C, hC⟩ := ns_exists_conductor hfin; let hns := And.intro h0 hadd
  let Sp := {x | 0 < x ∧ x ∈ S}; let m := sInf Sp
  have hm0 : 0 < m ∧ m ∈ S := Nat.sInf_mem (s := Sp) ⟨max C 1, by omega, hC _ (le_max_left C 1)⟩
  have hmin : ∀ y, 0 < y ∧ y ∈ S → m ≤ y := fun _ => Nat.sInf_le (s := Sp)
  have hmg : 2 ≤ m := by by_contra; exact h1 ((show m = 1 by omega) ▸ hm0.2)
  let Qs (r) := {k | k * m + r ∈ S}; let q (r : ℕ) := sInf (Qs r)
  have hqm (r) : q r * m + r ∈ S := Nat.sInf_mem (s := Qs r) ⟨C, hC _ (by nlinarith)⟩
  have hqmin (r k : ℕ) (hk : k * m + r ∈ S) : q r ≤ k := Nat.sInf_le (s := Qs r) hk
  let I := Ico 1 m; let Q := I.sup q
  have hqle : ∀ r ∈ I, q r ≤ Q := fun _ hr => le_sup (f := q) hr
  clear_value m q Q; clear Sp Qs C hC
  have hqp : ∀ r ∈ I, 1 ≤ q r := fun r hr => by
    rw [mem_Ico] at hr; by_contra
    have := hmin r ⟨by omega, by simpa [show q r = 0 by omega] using hqm r⟩; omega
  have h1I : 1 ∈ I := mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hQp : 1 ≤ Q := (hqp 1 h1I).trans (hqle 1 h1I)
  let M := (Q + 1) * m; let B := 2 * M + 2; let a := 2 * Q * B * M + 4
  have hMg : 4 ≤ M := Nat.mul_le_mul (Nat.succ_le_succ hQp) hmg
  have hQBa : 2 * (Q * B) < a := by
    have h := Nat.mul_le_mul_left (2 * Q * B) hMg
    have : 1 ≤ Q * B := Nat.mul_pos hQp (by dsimp only [B]; omega)
    rw [show 2 * Q * B * 4 = 8 * (Q * B) by ring] at h; dsimp only [a]; omega
  have hBa : 2 * B < a :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left B hQp)) hQBa
  have ham : 2 * a ≤ a * m := (Nat.mul_comm 2 a).trans_le (Nat.mul_le_mul_left a hmg)
  let g0 := a * m; let g1 := g0 - 1; let g2 := g0 - B + 1; let g3 := g0 - B
  let gr (r) := a * r + q r * B - 1
  let G0 : Finset ℕ := {g0, g1, g2, g3}; let G : Finset ℕ := G0 ∪ I.image gr
  let cl := nsClose (G : Set ℕ)
  have hrb : ∀ r ∈ I, 1 ≤ q r * B ∧ a ≤ gr r ∧ gr r ≤ g0 := fun r hr => by
    obtain ⟨h1, h2⟩ := mem_Ico.mp hr; have hqB := Nat.mul_le_mul_right B (hqle r hr)
    have h1q : 1 ≤ q r * B := Nat.mul_pos (hqp r hr) (by dsimp only [B]; omega)
    have har : a ≤ a * r := by simpa using Nat.mul_le_mul_left a h1
    have hrg : a * r + a ≤ g0 := by simpa [g0, mul_add] using Nat.mul_le_mul_left a h2
    have hqa : q r * B < a := lt_of_le_of_lt hqB (by omega)
    dsimp only [gr]; omega
  have hG (g) (h : g ∈ G0) : g ∈ cl := nsClose_sub (mem_coe.mpr (mem_union_left _ h))
  have hg0 := hG g0 (by simp [G0]); have hg1 := hG g1 (by simp [G0])
  have hg2 := hG g2 (by simp [G0]); have hg3 := hG g3 (by simp [G0])
  refine ⟨G, a, by omega, isNumericalSemigroup_of_coprime_pair (p := g1) (by omega) hg1
    ((show g1 + 1 = g0 by omega) ▸ hg0), fun t htp htS => ?_, fun t htS => ?_⟩
  · have hle : ∀ g ∈ G, g ≤ a * t := fun g hg => (show g ≤ g0 by
      rcases mem_union.mp hg with h | h
      · simp only [G0, mem_insert, mem_singleton] at h
        rcases h with rfl | rfl | rfl | rfl <;> omega
      · obtain ⟨r, hr, rfl⟩ := mem_image.mp h; exact (hrb r hr).2.2).trans
      (Nat.mul_le_mul_left a (hmin t ⟨htp, htS⟩))
    let k := t / m; let r := t % m
    have hrl : r < m := Nat.mod_lt t (by omega); have hdiv := Nat.div_add_mod t m
    rcases Nat.eq_zero_or_pos r with hr0 | hrp
    · have hat : a * t = k * g0 := by
        have ht0 : m * k = t := by dsimp only [k, r] at hdiv hr0 ⊢; omega
        dsimp only [g0]; rw [← ht0]; ring
      have : (k - 1) * g0 + g0 = k * g0 := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (Nat.div_pos (hmin t ⟨htp, htS⟩) hm0.1)]
      exact ⟨hat ▸ nsMul k hg0, (show a * t - 1 = g1 + (k - 1) * g0 by omega) ▸
        nsClose_add hg1 (nsMul (k - 1) hg0), hle⟩
    · have hrI : r ∈ I := mem_Ico.mpr ⟨hrp, hrl⟩
      have hqk : q r ≤ k := hqmin r k (show k * m + r ∈ S by
        rwa [show k * m + r = t by rw [mul_comm]; exact hdiv])
      have hrm : gr r ∈ cl := nsClose_sub
        (mem_coe.mpr (mem_union_right _ (mem_image_of_mem gr hrI)))
      have h1 : a * t = gr r + q r * g3 + (k - q r) * g0 + 1 := by
        have hg3B : q r * g3 + q r * B = q r * g0 := by
          rw [← mul_add, show g3 + B = g0 by omega]
        have hqk0 : q r * g0 + (k - q r) * g0 = k * g0 := by
          rw [← add_mul, Nat.add_sub_of_le hqk]
        have hgr1 : gr r + 1 = a * r + q r * B := by
          have := (hrb r hrI).1; dsimp only [gr]; omega
        have hkg : k * g0 + a * r = a * t := by dsimp only [g0]; rw [← hdiv]; ring
        linarith only [hg3B, hqk0, hgr1, hkg]
      have : (q r - 1) * g3 + g3 = q r * g3 := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (hqp r hrI)]
      exact ⟨(show a * t = gr r + (q r - 1) * g3 + g2 + (k - q r) * g0 by omega) ▸
          nsClose_add (nsClose_add (nsClose_add hrm (nsMul (q r - 1) hg3)) hg2)
            (nsMul (k - q r) hg0),
        (show a * t - 1 = gr r + q r * g3 + (k - q r) * g0 by omega) ▸
          nsClose_add (nsClose_add hrm (nsMul (q r) hg3)) (nsMul (k - q r) hg0), hle⟩
  · have htp : 1 ≤ t := Nat.pos_of_ne_zero fun h => htS (h ▸ h0)
    have htl : t < M := Nat.lt_of_not_ge fun hge => htS (by
      let k := t / m; let r := t % m
      have hrl : r < m := Nat.mod_lt t hm0.1; have hdiv := Nat.div_add_mod t m
      have hkQ : Q + 1 ≤ k := (Nat.le_div_iff_mul_le hm0.1).mpr hge
      rcases Nat.eq_zero_or_pos r with hr0 | hrp
      · have htk : t = k * m := by change t % m = 0 at hr0; rw [← hdiv, hr0, add_zero, mul_comm]
        exact htk ▸ ns_nsmul hns k hm0.2
      · have hqk : q r ≤ k := (hqle r (mem_Ico.mpr ⟨hrp, hrl⟩)).trans (by omega)
        have hteq : t = (k - q r) * m + (q r * m + r) := by
          rw [← add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hqk, mul_comm]
          exact hdiv.symm
        exact hteq ▸ hadd _ (ns_nsmul hns (k - q r) hm0.2) _ (hqm r))
    have hno (e) (he : e ≤ 1) (hm' : a * t - e ∈ cl) : False := by
      obtain ⟨u0, u1, u2, u3, v, hv⟩ := AddSubmonoid.closure_induction
        (motive := fun y _ => ∃ (u0 u1 u2 u3 : ℕ) (v : ℕ → ℕ),
          y = u0 * g0 + u1 * g1 + u2 * g2 + u3 * g3 + ∑ r ∈ I, v r * gr r)
        (fun g hg => (mem_union.mp (mem_coe.mp hg)).elim (fun h => by
            simp only [G0, mem_insert, mem_singleton] at h
            rcases h with rfl | rfl | rfl | rfl
            · exact ⟨1, 0, 0, 0, 0, by simp⟩
            · exact ⟨0, 1, 0, 0, 0, by simp⟩
            · exact ⟨0, 0, 1, 0, 0, by simp⟩
            · exact ⟨0, 0, 0, 1, 0, by simp⟩) fun h => by
            obtain ⟨r, hr, rfl⟩ := mem_image.mp h
            exact ⟨0, 0, 0, 0, fun i => if i = r then 1 else 0, by
              rw [← add_sum_erase I (fun i => (if i = r then 1 else 0) * gr i) hr, if_pos rfl,
                sum_eq_zero fun i hi => by simp [(mem_erase.mp hi).1]]; simp⟩)
        ⟨0, 0, 0, 0, 0, by simp⟩ (fun _ _ _ _ ⟨a0, a1, a2, a3, v, hv⟩ ⟨b0, b1, b2, b3, w, hw⟩ =>
          ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3, fun r => v r + w r, by
            simp only [hv, hw, Nat.add_mul, sum_add_distrib]; ring⟩) hm'
      let S0 := ∑ r ∈ I, v r; let Sq := ∑ r ∈ I, v r * q r; let U := u0 + u1 + u2 + u3
      let T := U + S0; let N := U * m + ∑ r ∈ I, v r * r; let K := u1 + u2 * (B - 1) + u3 * B + S0
      have hSa : S0 * a ≤ 2 * ∑ r ∈ I, v r * gr r := by
        dsimp only [S0]; rw [sum_mul, mul_sum]; exact sum_le_sum fun r hr =>
          (Nat.mul_le_mul_left (v r) (hrb r hr).2.1).trans (Nat.le_mul_of_pos_left _ (by omega))
      have hg3a : a ≤ 2 * g3 := by dsimp only [g3, g0]; omega
      have hgord : g3 ≤ g2 ∧ g2 ≤ g1 ∧ g1 ≤ g0 := by dsimp only [g3, g2, g1, g0]; omega
      have h2g (u g) (hg : a ≤ 2 * g) : u * a ≤ 2 * (u * g) := by
        simpa [Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left u hg
      have hUa : U * a ≤ 2 * (u0 * g0 + u1 * g1 + u2 * g2 + u3 * g3) := by
        have := h2g u0 g0 (by omega); have := h2g u1 g1 (by omega)
        have := h2g u2 g2 (by omega); have := h2g u3 g3 hg3a
        simpa only [U, Nat.add_mul] using (by omega :
          u0 * a + u1 * a + u2 * a + u3 * a ≤ 2 * (u0 * g0 + u1 * g1 + u2 * g2 + u3 * g3))
      have hTa0 : T * a ≤ 2 * t * a := by
        have hle1 : a * t - e ≤ a * t := Nat.sub_le _ _
        have : U * a + S0 * a ≤ 2 * (a * t) := by omega
        simpa only [T, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm a t] using this
      have hT2 : T ≤ 2 * t := Nat.le_of_mul_le_mul_right hTa0 (by dsimp only [a]; omega)
      have hsr : (∑ r ∈ I, v r * gr r) + S0 = a * (∑ r ∈ I, v r * r) + Sq * B := by
        rw [← sum_add_distrib, mul_sum, sum_mul, ← sum_add_distrib]
        exact sum_congr rfl fun r hr => by
          have := (hrb r hr).1; rw [show v r * gr r + v r = v r * (gr r + 1) by ring,
            show gr r + 1 = a * r + q r * B by dsimp only [gr]; omega]; ring
      have hTa0' : T * (Q * B) + 4 ≤ a := by
        have h := Nat.mul_le_mul_right (Q * B) (show T ≤ 2 * M by omega)
        rw [show 2 * M * (Q * B) = 2 * Q * B * M by ring] at h; dsimp only [a]; omega
      have hB1 : 1 ≤ B := by dsimp only [B]; omega
      have hg10 : g1 + 1 = g0 := by dsimp only [g1, g0]; omega
      have hg20 : g2 + (B - 1) = g0 := by dsimp only [g2, g0]; omega
      have hg30 : g3 + B = g0 := by dsimp only [g3, g0]; omega
      have haN : a * N = (u0 + u1 + u2 + u3) * g0 + a * ∑ r ∈ I, v r * r := by
        dsimp only [N, U, g0]; ring
      have hate : a * t = u0 * g0 + u1 * g1 + u2 * g2 + u3 * g3 + (∑ r ∈ I, v r * gr r) + e :=
        (Nat.sub_add_cancel (he.trans (Nat.mul_pos (by dsimp only [a]; omega) htp))).symm.trans
          (congrArg (· + e) hv)
      have hSq : Sq ≤ S0 * Q := by
        rw [sum_mul]; exact sum_le_sum fun _ hr => Nat.mul_le_mul_left _ (hqle _ hr)
      have hd : (∑ r ∈ I, v r * (q r * m + r)) = Sq * m + ∑ r ∈ I, v r * r := by
        rw [sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
      have hBdef : B = 2 * M + 2 := rfl
      have hKdef : K = u1 + u2 * (B - 1) + u3 * B + S0 := rfl
      have hTdef : T = U + S0 := rfl; have hUdef : U = u0 + u1 + u2 + u3 := rfl
      have hNdef : N = U * m + ∑ r ∈ I, v r * r := rfl
      clear_value M B a g0 g1 g2 g3 gr K T U N S0 Sq
      have heq : a * t + K = a * N + (e + Sq * B) := by
        have hu1 : u1 * g1 + u1 = u1 * g0 := by rw [← hg10]; ring
        have hu2 : u2 * g2 + u2 * (B - 1) = u2 * g0 := by rw [← hg20]; ring
        have hu3 : u3 * g3 + u3 * B = u3 * g0 := by rw [← hg30]; ring
        have hu0 : (u0 + u1 + u2 + u3) * g0 = u0 * g0 + u1 * g0 + u2 * g0 + u3 * g0 := by ring
        linarith only [hate, hKdef, haN, hsr, hu1, hu2, hu3, hu0]
      have hSqB : Sq * B ≤ T * (Q * B) := (Nat.mul_le_mul_right B hSq).trans
        ((Nat.mul_assoc S0 Q B).le.trans
          (Nat.mul_le_mul_right (Q * B) (hTdef ▸ Nat.le_add_left S0 U)))
      have hu2B : u2 * (B - 1) ≤ u2 * B := Nat.mul_le_mul_left u2 (Nat.sub_le B 1)
      have hKB : K ≤ T * (Q * B) := (show K ≤ T * B by
        have h1 : u1 ≤ u1 * B := Nat.le_mul_of_pos_right u1 hB1
        have h2 : S0 ≤ S0 * B := Nat.le_mul_of_pos_right S0 hB1
        rw [hKdef, hTdef, hUdef, add_mul, add_mul, add_mul, add_mul]; omega).trans
          (Nat.mul_le_mul_left T (Nat.le_mul_of_pos_left B hQp))
      have htN : t = N := ap_eq heq hTa0' hSqB hKB he
      have hu1U : u1 ≤ U := by rw [hUdef]; omega
      have hu1S : u1 + S0 ≤ 2 * M :=
        (hTdef ▸ Nat.add_le_add_right hu1U S0).trans (hT2.trans (Nat.mul_le_mul_left 2 htl.le))
      have heqK : e + Sq * B = u1 + u2 * (B - 1) + u3 * B + S0 :=
        Nat.add_left_cancel (by rw [htN, hKdef] at heq; exact heq.symm)
      have hu23 : Sq ≤ u2 + u3 := ap_le heqK hu2B hu1S hBdef
      exact htS ((show t = (U - Sq) * m + ∑ r ∈ I, v r * (q r * m + r) by
        have hsu : Sq ≤ U := by rw [hUdef]; omega
        rw [hd, ← add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hsu, ← hNdef, htN]) ▸
          hadd _ (ns_nsmul hns (U - Sq) hm0.2) _
            (ns_sum hns I _ fun r _ => ns_nsmul hns (v r) (hqm r)))
    exact ⟨fun h => hno 0 (Nat.zero_le 1) h, hno 1 le_rfl⟩
private def nsMinGen (S : Set ℕ) : Set ℕ :=
  {g : ℕ | g ∈ S ∧ 0 < g ∧ ∀ a ∈ S, ∀ b ∈ S, 0 < a → 0 < b → a + b ≠ g}
private theorem nsClose_subset_of_subset {H S : Set ℕ} (h0 : 0 ∈ S)
    (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) (hHS : H ⊆ S) : nsClose H ⊆ S := fun _ =>
  AddSubmonoid.closure_induction (fun _ h => hHS h) h0 fun _ _ _ _ x y => hadd _ x _ y
private theorem nsClose_eq_iff_nsMinGen_subset {H S : Set ℕ} (h0 : 0 ∈ S)
    (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) (hHS : H ⊆ S) : nsClose H = S ↔ nsMinGen S ⊆ H := by
  have sub := nsClose_subset_of_subset h0 hadd hHS
  refine ⟨fun heq g ⟨hgS, hgp, hgi⟩ => ?_, fun hmin => Set.Subset.antisymm sub fun s hs => ?_⟩
  · rcases AddSubmonoid.closure_induction
        (motive := fun x _ => x = 0 ∨ x ∈ H ∨ ∃ a ∈ S, ∃ b ∈ S, 0 < a ∧ 0 < b ∧ a + b = x)
        (fun _ => Or.inr ∘ Or.inl) (Or.inl rfl) (fun x y hx hy ix iy => by
          rcases Nat.eq_zero_or_pos x with rfl | xp
          · simpa using iy
          · rcases Nat.eq_zero_or_pos y with rfl | yp
            · simpa using ix
            · exact Or.inr (Or.inr ⟨x, sub hx, y, sub hy, xp, yp, rfl⟩))
        (show g ∈ nsClose H from heq ▸ hgS) with rfl | hg | ⟨a, ha, b, hb, p, q, e⟩
    · omega
    · exact hg
    · exact (hgi a ha b hb p q e).elim
  · induction s using Nat.strong_induction_on with
    | h s ih =>
      rcases Nat.eq_zero_or_pos s with rfl | sp
      · exact nsClose_zero H
      · by_cases n : ∃ a ∈ S, ∃ b ∈ S, 0 < a ∧ 0 < b ∧ a + b = s
        · obtain ⟨a, ha, b, hb, _, _, rfl⟩ := n
          exact nsClose_add (ih a (by omega) ha) (ih b (by omega) hb)
        · exact nsClose_sub (hmin ⟨hs, sp, fun a ha b hb p q e => n ⟨a, ha, b, hb, p, q, e⟩⟩)

/-- The degree-`a * m` global-section exponent slice `{j <= a * m | j in S_1, a * m - j in S_2}`
associated to a two-chart pinched rational monomial curve with cusp semigroups `S_1, S_2`. -/
def pinchSlice (S₁ S₂ : Set ℕ) (a m : ℕ) : Set ℕ :=
  {j : ℕ | j ≤ a * m ∧ j ∈ S₁ ∧ a * m - j ∈ S₂}

/-- Combinatorial very-ampleness criterion for `L_a^{\otimes m}` on the two-chart pinched rational
monomial curve with cusp semigroups `S_1, S_2`: both endpoints `0` and `a * m` belong to `pinchSlice
S_1 S_2 a m`, the slice generates `S_1`, and the reflected slice `a * m - j` generates `S_2`. -/
def IsPinchVeryAmple (S₁ S₂ : Set ℕ) (a m : ℕ) : Prop :=
  a * m ∈ S₁ ∧ a * m ∈ S₂ ∧
  (AddSubmonoid.closure (pinchSlice S₁ S₂ a m) : Set ℕ) = S₁ ∧
  (AddSubmonoid.closure ((fun j => a * m - j) '' pinchSlice S₁ S₂ a m) : Set ℕ) = S₂

section S3
open Set
private theorem isPinchVeryAmple_univ_iff {S₂ : Set ℕ} (hS₂ : IsNumericalSemigroup S₂)
    {a m : ℕ} (ha : 0 < a) (hm : 0 < m) : IsPinchVeryAmple univ S₂ a m ↔
      a * m ∈ S₂ ∧ a * m - 1 ∈ S₂ ∧ ∀ g ∈ nsMinGen S₂, g ≤ a * m := by
  have hs : (fun j => a * m - j) '' pinchSlice univ S₂ a m ⊆ S₂ := by
    rintro _ ⟨_, ⟨_, _, h⟩, rfl⟩; exact h
  have e2 := nsClose_eq_iff_nsMinGen_subset hS₂.1 hS₂.2.1 hs
  exact ⟨fun ⟨_, h0, h1, h2⟩ => ⟨h0, ((nsClose_eq_iff_nsMinGen_subset (mem_univ 0)
    (fun _ _ _ _ => mem_univ _) (subset_univ _)).mp h1
      ⟨mem_univ 1, Nat.one_pos, fun _ _ _ _ _ _ => by omega⟩).2.2, fun g hg => by
        obtain ⟨_, _, e⟩ := e2.mp h2 hg; dsimp only at e; omega⟩,
    fun ⟨h0, h1, hle⟩ => ⟨trivial, h0, ns_eq_univ_of_one_mem (nsClose_zero _)
      (fun _ x _ y => nsClose_add x y) (nsClose_sub ⟨Nat.mul_pos ha hm, trivial, h1⟩),
      e2.mpr fun g hg => ⟨a * m - g, ⟨by omega, trivial,
        by simpa [Nat.sub_sub_self (hle g hg)] using hg.1⟩, Nat.sub_sub_self (hle g hg)⟩⟩⟩
private theorem pvaEq {G T : Set ℕ} (hG : IsNumericalSemigroup (nsClose G)) {a : ℕ} (b : ℕ)
    (ha : 0 < a)
    (hb : ∀ g ∈ G, g ≤ b) (h0 : 0 ∈ T) (hT : ∀ m, 0 < m →
      ((a * m ∈ nsClose G ∧ a * m - 1 ∈ nsClose G) ↔ m ∈ T) ∧ (m ∈ T → b ≤ a * m)) :
    {0} ∪ {m | 0 < m ∧ IsPinchVeryAmple univ (nsClose G) a m} = T := by
  ext m; rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [h0]
  · simp only [mem_union, mem_singleton_iff, mem_ofPred_eq, Nat.ne_of_gt hm, false_or,
      hm, true_and, isPinchVeryAmple_univ_iff hG ha hm]; obtain ⟨h1, h2⟩ := hT m hm
    exact ⟨fun h => h1.mp ⟨h.1, h.2.1⟩, fun h => ⟨(h1.mpr h).1, (h1.mpr h).2, fun g hg =>
      (hb g ((nsClose_eq_iff_nsMinGen_subset hG.1 hG.2.1 fun _ => nsClose_sub).mp rfl hg)).trans
        (h2 h)⟩⟩
private theorem mem_nsClose_two_five_iff (n : ℕ) :
    n ∈ nsClose {2, 5} ↔ n = 0 ∨ n = 2 ∨ 4 ≤ n := by
  refine ⟨AddSubmonoid.closure_induction (motive := fun x _ => x = 0 ∨ x = 2 ∨ 4 ≤ x)
    (by rintro _ (rfl | rfl) <;> omega) (Or.inl rfl) fun _ _ _ _ _ _ => by omega, fun _ => ?_⟩
  have h2 : 2 ∈ nsClose {2, 5} := nsClose_sub (Or.inl rfl)
  have := Nat.div_add_mod n 2; rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h
  · exact (show n = n / 2 * 2 by omega) ▸ nsMul (n / 2) h2
  · exact (show n = (n / 2 - 2) * 2 + 5 by omega) ▸
      nsClose_add (nsMul (n / 2 - 2) h2) (nsClose_sub (Or.inr rfl))
private theorem mem34 (n : ℕ) : n ∈ nsClose {3, 4} ↔ n = 0 ∨ n = 3 ∨ n = 4 ∨ 6 ≤ n := by
  refine ⟨AddSubmonoid.closure_induction (motive := fun x _ => x = 0 ∨ x = 3 ∨ x = 4 ∨ 6 ≤ x)
    (by rintro _ (rfl | rfl) <;> omega) (Or.inl rfl) fun _ _ _ _ _ _ => by omega, fun _ => ?_⟩
  have h3 : 3 ∈ nsClose {3, 4} := nsClose_sub (Or.inl rfl)
  have h4 : 4 ∈ nsClose {3, 4} := nsClose_sub (Or.inr rfl); have := Nat.div_add_mod n 3
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h
  · exact (show n = n / 3 * 3 by omega) ▸ nsMul (n / 3) h3
  · exact (show n = (n / 3 - 1) * 3 + 4 by omega) ▸ nsClose_add (nsMul (n / 3 - 1) h3) h4
  · exact (show n = (n / 3 - 2) * 3 + 2 * 4 by omega) ▸ nsClose_add (nsMul (n / 3 - 2) h3)
      (nsMul 2 h4)
private theorem isNumericalSemigroup_three_four : IsNumericalSemigroup (nsClose {3, 4}) :=
  isNumericalSemigroup_of_coprime_pair (p := 3) (by omega) (nsClose_sub (by simp))
    (nsClose_sub (by simp))
private theorem pinch_cuspidalQuartic_deg_one :
    {0} ∪ {m | 0 < m ∧ IsPinchVeryAmple univ (nsClose {3, 4}) 1 m} =
      {0, 4} ∪ {m : ℕ | 7 ≤ m} ∧
    {0} ∪ {m | 0 < m ∧ m ∈ nsClose {3, 4}} = nsClose {3, 4} :=
  ⟨pvaEq isNumericalSemigroup_three_four 4 Nat.one_pos (by rintro _ (rfl | rfl) <;> omega) (by simp)
    fun _ _ => by simp only [one_mul, mem34, mem_union, mem_insert_iff,
      mem_singleton_iff, mem_ofPred_eq]; omega,
    Set.ext fun _ => by
      simp only [mem_union, mem_singleton_iff, mem_ofPred_eq, mem34]; omega⟩
private theorem pinch_cuspidalQuartic_deg_two :
    {0} ∪ {m | 0 < m ∧ IsPinchVeryAmple univ (nsClose {3, 4}) 2 m} =
      nsClose {2, 5} ∧
    {0} ∪ {m | 0 < m ∧ 2 * m ∈ nsClose {3, 4}} = {0} ∪ {m | 2 ≤ m} :=
  ⟨pvaEq isNumericalSemigroup_three_four 4 (by omega) (by rintro _ (rfl | rfl) <;> omega)
    (nsClose_zero _) fun _ _ => by simp only [mem34, mem_nsClose_two_five_iff]; omega,
    Set.ext fun _ => by
      simp only [mem_union, mem_singleton_iff, mem_ofPred_eq, mem34]; omega⟩
private theorem not_pinch_deg_one_two_five (S₁ S₂ : Set ℕ) (hS₁ : IsNumericalSemigroup S₁) :
    {0} ∪ {m | 0 < m ∧ IsPinchVeryAmple S₁ S₂ 1 m} ≠ nsClose {2, 5} := fun heq => by
  have h2m : 2 ∈ nsClose {2, 5} := nsClose_sub (Or.inl rfl); rw [← heq] at h2m
  obtain ⟨_, _, hcl1, hcl2⟩ := (h2m.resolve_left (by simp)).2; simp only [one_mul] at hcl1 hcl2
  by_cases h1 : 1 ∈ pinchSlice S₁ S₂ 1 2
  · have clU (H : Set ℕ) (h : 1 ∈ H) : nsClose H = univ :=
      ns_eq_univ_of_one_mem (nsClose_zero _) (fun _ x _ y => nsClose_add x y) (nsClose_sub h)
    have u1 := ns_eq_univ_of_one_mem hS₁.1 hS₁.2.1 h1.2.1
    have u2 := hcl2.symm.trans (clU _ ⟨1, h1, rfl⟩); have hi : 1 ∈ nsClose {2, 5} := by
      rw [← heq]; exact Or.inr ⟨Nat.one_pos, by simp [u1], by simp [u2],
        (clU (pinchSlice S₁ S₂ 1 1) ⟨le_rfl, by simp [u1], by simp [u2]⟩).trans u1.symm,
        (clU ((1 - ·) '' pinchSlice S₁ S₂ 1 1)
          ⟨0, (⟨by omega, by simp [u1], by simp [u2]⟩ : 0 ∈ pinchSlice S₁ S₂ 1 1), rfl⟩).trans
          u2.symm⟩
    rw [mem_nsClose_two_five_iff] at hi; omega
  · obtain ⟨C, hC⟩ := ns_exists_conductor hS₁.2.2
    have := AddSubmonoid.closure_induction (motive := fun x _ => x % 2 = 0)
      (fun j hj => by have := hj.1; have : j ≠ 1 := fun e => h1 (e ▸ hj); omega) rfl
      (fun _ _ _ _ _ _ => by omega)
      (show 2 * C + 1 ∈ (AddSubmonoid.closure (pinchSlice S₁ S₂ 1 2) : Set ℕ) from
        hcl1.symm ▸ hC (2 * C + 1) (by omega))
    omega
private theorem mem4910 (n : ℕ) : n ∈ nsClose {4, 9, 10} ↔
    n = 0 ∨ n = 4 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ 16 ≤ n := by
  refine ⟨AddSubmonoid.closure_induction (motive := fun x _ =>
      x = 0 ∨ x = 4 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ 16 ≤ x)
    (by rintro _ (rfl | rfl | rfl) <;> omega) (Or.inl rfl) fun _ _ _ _ _ _ => by omega, fun _ => ?_⟩
  have mk (a b c) : a * 4 + b * 9 + c * 10 ∈ nsClose {4, 9, 10} := nsClose_add
    (nsClose_add (nsMul a (nsClose_sub (by simp))) (nsMul b (nsClose_sub (by simp))))
    (nsMul c (nsClose_sub (by simp)))
  have := Nat.div_add_mod n 4; let q := n / 4
  rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with h | h | h | h
  · exact (show n = q * 4 + 0 * 9 + 0 * 10 by omega) ▸ mk q 0 0
  · exact (show n = (q - 2) * 4 + 1 * 9 + 0 * 10 by omega) ▸ mk (q - 2) 1 0
  · exact (show n = (q - 2) * 4 + 0 * 9 + 1 * 10 by omega) ▸ mk (q - 2) 0 1
  · exact (show n = (q - 4) * 4 + 1 * 9 + 1 * 10 by omega) ▸ mk (q - 4) 1 1
private theorem isNumericalSemigroup_four_nine_ten :
    IsNumericalSemigroup (nsClose {4, 9, 10}) :=
  isNumericalSemigroup_of_coprime_pair (p := 9) (by omega) (nsClose_sub (by simp))
    (nsClose_sub (by simp))
private theorem pinch_simultaneous_two_five_deg_five :
    {0} ∪ {m | 0 < m ∧ IsPinchVeryAmple univ (nsClose {4, 9, 10}) 5 m} =
      nsClose {2, 5} ∧
    {0} ∪ {m | 0 < m ∧ 5 * m ∈ nsClose {4, 9, 10}} = nsClose {2, 5} :=
  ⟨pvaEq isNumericalSemigroup_four_nine_ten 10 (by omega)
    (by rintro _ (rfl | rfl | rfl) <;> omega) (nsClose_zero _)
    fun _ _ => by simp only [mem4910, mem_nsClose_two_five_iff]; omega,
    Set.ext fun _ => by
      simp only [mem_union, mem_singleton_iff, mem_ofPred_eq, mem4910,
        mem_nsClose_two_five_iff]; omega⟩
private theorem not_pinch_simultaneous_two_five_le_four (S₂ : Set ℕ)
    (hS₂ : IsNumericalSemigroup S₂) {a : ℕ} (ha1 : 1 ≤ a) (ha4 : a ≤ 4) :
    ¬ ({0} ∪ {m | 0 < m ∧ IsPinchVeryAmple univ S₂ a m} = nsClose {2, 5} ∧
       {0} ∪ {m | 0 < m ∧ a * m ∈ S₂} = nsClose {2, 5}) := by
  rintro ⟨hva, hbpf⟩; have hns := And.intro hS₂.1 hS₂.2.1
  have mv (m) (hm : 0 < m) (h : m ∈ nsClose {2, 5}) := by
    rw [← hva] at h; exact (isPinchVeryAmple_univ_iff hS₂ ha1 hm).mp
      (h.resolve_left (by simp [Nat.ne_of_gt hm])).2
  have h2 := mv 2 (by omega) (nsClose_sub (by simp))
  have h5 := mv 5 (by omega) (nsClose_sub (by simp))
  have h3 : a * 3 ∉ S₂ := fun h => by
    have c : 3 ∈ nsClose {2, 5} := by rw [← hbpf]; exact Or.inr ⟨by omega, h⟩
    rw [mem_nsClose_two_five_iff] at c; omega
  have kd (k g) (h : g ∈ S₂) (e : k * g = a * 3) : False := h3 (e ▸ ns_nsmul hns k h)
  have sd (x y) (hx : x ∈ S₂) (hy : y ∈ S₂) (e : x + y = a * 3) : False :=
    h3 (e ▸ hS₂.2.1 x hx y hy)
  have bad (p n) (hn : n ∈ S₂) (hno : ¬ (n = 0 ∨ p ≤ n ∧ n ≤ p + 1 ∨ 2 * p ≤ n ∧ n ≤ 2 * p + 2 ∨
      3 * p ≤ n)) (hp : ∀ g ∈ nsMinGen S₂, ¬ (g ≠ p ∧ g ≠ p + 1)) : False := by
    rw [← (nsClose_eq_iff_nsMinGen_subset hS₂.1 hS₂.2.1 (H := nsMinGen S₂)
      fun _ h => h.1).mpr Subset.rfl] at hn
    exact hno (AddSubmonoid.closure_induction
      (motive := fun z _ => z = 0 ∨ p ≤ z ∧ z ≤ p + 1 ∨ 2 * p ≤ z ∧ z ≤ 2 * p + 2 ∨ 3 * p ≤ z)
      (by rintro _ (rfl | rfl) <;> omega) (Or.inl rfl) (fun _ _ _ _ _ _ => by omega)
      (nsClose_subset_of_subset (nsClose_zero {p, p + 1}) (fun _ x _ y => nsClose_add x y)
        (fun g hg => nsClose_sub
          (by simp only [mem_insert_iff, mem_singleton_iff]; have := hp g hg; omega)) hn))
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 by omega) with rfl | rfl | rfl | rfl
  · exact kd 3 1 h2.2.1 rfl
  · exact kd 2 3 h2.2.1 rfl
  · refine bad 5 14 h5.2.1 (by omega) fun g hg h => ?_
    have := h2.2.2 g hg; have := hg.2.1
    rcases (show g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 by omega) with rfl | rfl | rfl | rfl
    · exact kd 9 1 hg.1 rfl
    · exact sd 4 5 (ns_nsmul hns 2 hg.1) h2.2.1 rfl
    · exact kd 3 3 hg.1 rfl
    · exact sd 4 5 hg.1 h2.2.1 rfl
  · refine bad 7 20 h5.1 (by omega) fun g hg h => ?_
    have := h2.2.2 g hg; have := hg.2.1
    rcases (show g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact kd 12 1 hg.1 rfl
    · exact kd 6 2 hg.1 rfl
    · exact kd 4 3 hg.1 rfl
    · exact kd 3 4 hg.1 rfl
    · exact sd 5 7 hg.1 h2.2.1 rfl
    · exact kd 2 6 hg.1 rfl
end S3

/-! ## Section 4: Pinched Monomial Curves and Complete Realization Theorems -/

/-- The affine monomial-curve subalgebra `k[S] = oplus_{s in S} k * T^s subseteq k[T]` associated
to a
numerical semigroup `S` over a commutative ring `k`. -/
noncomputable def semigroupSubalg (k : Type u) [CommRing k] (S : Set ℕ)
    (hS : IsNumericalSemigroup S) :
    Subalgebra k (Polynomial k) where
  carrier := {p : Polynomial k | ∀ s : ℕ, p.coeff s ≠ 0 → s ∈ S}
  zero_mem' _ hs := False.elim (hs (Polynomial.coeff_zero _))
  one_mem' s hs := (eq_or_ne s 0).elim (fun h => h.symm ▸ hS.1) fun h =>
      False.elim (hs (Polynomial.coeff_one.trans (if_neg h)))
  add_mem' {p q} hp hq s hs := Or.elim
      (not_and_or.mp fun h : p.coeff s = 0 ∧ q.coeff s = 0 => hs ((Polynomial.coeff_add p q s).trans
          ((congrArg₂ (· + ·) h.1 h.2).trans (add_zero 0))))
      (hp s) (hq s)
  mul_mem' {p q} hp hq s hs :=
    let ⟨ab, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Polynomial.coeff_mul p q s) ▸ hs)
    Finset.mem_antidiagonal.mp hab ▸ hS.2.1 ab.1 (hp ab.1 (left_ne_zero_of_mul hne))
        ab.2 (hq ab.2 (right_ne_zero_of_mul hne))
  algebraMap_mem' r s hs := (eq_or_ne s 0).elim (fun h => h.symm ▸ hS.1) fun h =>
      False.elim (hs ((congrArg (fun f : k →+* Polynomial k => (f r).coeff s)
        Polynomial.algebraMap_eq).trans (Polynomial.coeff_C_of_ne_zero h)))
section S4a
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
private theorem memSA {k : Type u} [CommRing k] {S : Set ℕ}
    {hS : IsNumericalSemigroup S} (a : semigroupSubalg k S hS) {s : ℕ} (hs : a.1.coeff s ≠ 0) :
    s ∈ S :=
  let h : a.1 ∈ {p : Polynomial k | ∀ t : ℕ, p.coeff t ≠ 0 → t ∈ S} :=
    Subalgebra.mem_carrier.mpr a.2
  h s hs
private noncomputable def sMon (k : Type u) [CommRing k] {S : Set ℕ}
    (hS : IsNumericalSemigroup S) (s : ℕ) (hs : s ∈ S) : semigroupSubalg k S hS :=
  ⟨Polynomial.X ^ s, Subalgebra.mem_carrier.mp
    (show (Polynomial.X ^ s : Polynomial k) ∈
        {p : Polynomial k | ∀ t : ℕ, p.coeff t ≠ 0 → t ∈ S} from fun t ht =>
      (eq_or_ne t s).elim (fun h => h ▸ hs) fun h =>
        False.elim (ht ((Polynomial.coeff_X_pow s t).trans (if_neg h))))⟩
private theorem sMon0 (k : Type u) [CommRing k] {S : Set ℕ}
    (hS : IsNumericalSemigroup S) : sMon k hS 0 hS.1 = 1 :=
  Subtype.ext (pow_zero Polynomial.X)
private theorem sMon_mul (k : Type u) [CommRing k] {S : Set ℕ}
    (hS : IsNumericalSemigroup S) {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) :
    sMon k hS a ha * sMon k hS b hb = sMon k hS (a + b) (hS.2.1 a ha b hb) :=
  Subtype.ext (pow_add Polynomial.X a b).symm
private def sEv0 (k : Type u) [CommRing k] {S : Set ℕ} (hS : IsNumericalSemigroup S) :
    semigroupSubalg k S hS →+* k :=
  { toFun := fun a => a.1.coeff 0, map_zero' := Polynomial.coeff_zero 0,
    map_one' := Polynomial.coeff_one_zero, map_add' := fun a b => Polynomial.coeff_add a.1 b.1 0,
    map_mul' := fun a b => Polynomial.mul_coeff_zero a.1 b.1 }
private theorem saSpan (k : Type u) [CommRing k] {S : Set ℕ}
    (hS : IsNumericalSemigroup S) {H : Set ℕ} (hHS : H ⊆ S) (hclose : nsClose H = S)
    {R : Type u} [CommRing R] (φ : R →+* semigroupSubalg k S hS)
    (hC : ∀ r : k, algebraMap k (semigroupSubalg k S hS) r ∈ φ.range)
    (hH : ∀ g : ℕ, (hg : g ∈ H) → sMon k hS g (hHS hg) ∈ φ.range) :
    Function.Surjective φ := by
  have hmon : ∀ s : ℕ, (hs : s ∈ S) → sMon k hS s hs ∈ φ.range := fun s hs => by
    have hcl : s ∈ AddSubmonoid.closure H := by
      change s ∈ nsClose H; rwa [hclose]
    refine AddSubmonoid.closure_induction
      (motive := fun x _ => ∀ hx : x ∈ S, sMon k hS x hx ∈ φ.range)
      (fun g hg _ => hH g hg)
      (fun _ => by rw [sMon0]; exact φ.range.one_mem)
      (fun a b ha hb iha ihb _ => by
        have haS : a ∈ S := hclose ▸ (ha : a ∈ nsClose H)
        have hbS : b ∈ S := hclose ▸ (hb : b ∈ nsClose H)
        rw [← sMon_mul k hS haS hbS]
        exact φ.range.mul_mem (iha haS) (ihb hbS)) hcl hs
  intro p
  have hp : p = ∑ s ∈ p.1.support.attach, algebraMap k (semigroupSubalg k S hS) (p.1.coeff s.1) *
        sMon k hS s.1 (memSA p (Polynomial.mem_support_iff.mp s.2)) :=
    Subtype.ext (by
      conv_lhs => rw [p.1.as_sum_support_C_mul_X_pow, ← Finset.sum_attach p.1.support]
      rw [AddSubmonoidClass.coe_finsetSum]; rfl)
  rw [hp]; exact φ.range.sum_mem fun s _ => φ.range.mul_mem (hC _) (hmon s.1 _)

end S4a
/-- Over any field `k`, the monomial semigroup ring `k[S]` is NOT integrally closed (so the affine
curve `Spec k[S]` is singular and non-normal) whenever `S .= N`. -/
theorem not_isIntegrallyClosed_semigroupSubalg (k : Type u) [Field k] {S : Set ℕ}
    (hS : IsNumericalSemigroup S) (hne : S ≠ Set.univ) :
    ¬ IsIntegrallyClosed (semigroupSubalg k S hS) := by
  have h1 : 1 ∉ S := fun h => hne (ns_eq_univ_of_one_mem hS.1 hS.2.1 h)
  obtain ⟨C, hC⟩ := ns_exists_conductor hS.2.2
  let c : ℕ := max C 1
  have hc1 : 1 ≤ c := le_max_right C 1
  have hcS : c ∈ S := hC c (le_max_left C 1)
  have hc1S : c + 1 ∈ S := hC (c + 1) (le_trans (le_max_left C 1) (Nat.le_succ c))
  let A := semigroupSubalg k S hS
  let xc : A := sMon k hS c hcS
  let xc1 : A := sMon k hS (c + 1) hc1S
  have hxc_ne : xc ≠ 0 := fun h =>
    pow_ne_zero c (Polynomial.X_ne_zero (R := k)) (congrArg Subtype.val h)
  intro hIC
  let K := FractionRing A
  have hxcu : IsUnit (algebraMap A K xc) :=
    IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hxc_ne)
  let y : K := algebraMap A K xc1 * (hxcu.unit⁻¹ : Kˣ).val
  have hmul : y * algebraMap A K xc = algebraMap A K xc1 := by
    dsimp only [y]; rw [mul_assoc, IsUnit.val_inv_mul, mul_one]
  have hy_pow : y ^ c = algebraMap A K xc := by
    have hpow : y ^ c * (algebraMap A K xc) ^ c = (algebraMap A K xc1) ^ c := by
      rw [← mul_pow, hmul]
    have hrel : xc1 ^ c = xc * xc ^ c := Subtype.ext (by
      change (Polynomial.X ^ (c + 1)) ^ c = Polynomial.X ^ c * (Polynomial.X ^ c) ^ c
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring)
    rw [← map_pow, ← map_pow, hrel, map_mul, map_pow] at hpow
    exact (hxcu.pow c).mul_right_cancel hpow
  have hy_int : IsIntegral A y :=
    ⟨Polynomial.X ^ c - Polynomial.C xc, Polynomial.monic_X_pow_sub_C xc (by omega), by
      simp [hy_pow]⟩
  obtain ⟨a, ha⟩ := hIC.isIntegral_iff.mp hy_int
  have ha_eq : a * xc = xc1 := IsFractionRing.injective A K (by rw [map_mul, ha, hmul])
  have ha_poly : a.1 * Polynomial.X ^ c = Polynomial.X ^ (c + 1) := congrArg Subtype.val ha_eq
  have ha_X : a.1 = Polynomial.X :=
    mul_right_cancel₀ (pow_ne_zero c (Polynomial.X_ne_zero (R := k)))
      (ha_poly.trans (pow_succ' Polynomial.X c))
  exact h1 (memSA a (by rw [ha_X, Polynomial.coeff_X_one]; exact one_ne_zero))
section S4b
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
private noncomputable def sToL (k : Type u) [CommRing k] {S : Set ℕ}
    (hS : IsNumericalSemigroup S) :
    semigroupSubalg k S hS →ₐ[k] Localization.Away (Polynomial.X : Polynomial k) :=
  (IsScalarTower.toAlgHom k (Polynomial k)
    (Localization.Away (Polynomial.X : Polynomial k))).comp (semigroupSubalg k S hS).val
private noncomputable def sLEq (k : Type u) [CommRing k] {S : Set ℕ}
    (hS : IsNumericalSemigroup S) (c : ℕ) (hc1 : 1 ≤ c) (hc : ∀ s : ℕ, c ≤ s → s ∈ S) :
    Localization.Away (sMon k hS c (hc c le_rfl)) ≃ₐ[k]
      Localization.Away (Polynomial.X : Polynomial k) := by
  let A := semigroupSubalg k S hS
  let L := Localization.Away (Polynomial.X : Polynomial k)
  let xc : A := sMon k hS c (hc c le_rfl)
  have hxL : IsUnit (algebraMap (Polynomial k) L Polynomial.X) :=
    IsLocalization.Away.algebraMap_isUnit (Polynomial.X : Polynomial k)
  have hxcu : IsUnit (sToL k hS xc) := by
    change IsUnit (algebraMap (Polynomial k) L (Polynomial.X ^ c)); rw [map_pow]; exact hxL.pow c
  let toFun : Localization.Away xc →+* L := IsLocalization.Away.lift xc hxcu
  let xA : (Localization.Away xc)ˣ := (IsLocalization.Away.algebraMap_isUnit xc).unit
  have hX_mem : ∀ n : ℕ, c ≤ n → Polynomial.X ^ n ∈ A := fun n hn => (sMon k hS n (hc n hn)).2
  let x1 : Localization.Away xc :=
    algebraMap A (Localization.Away xc) (sMon k hS (c + 1) (hc (c + 1) (by omega))) * (xA⁻¹).val
  have hx1_xc : x1 * algebraMap A (Localization.Away xc) xc = algebraMap A (Localization.Away xc)
        (sMon k hS (c + 1) (hc (c + 1) (by omega))) := by
    dsimp only [x1]; rw [mul_assoc, IsUnit.val_inv_mul, mul_one]
  have hxS : ∀ s : ℕ, (hs : s ∈ S) →
      x1 ^ s = algebraMap A (Localization.Away xc) (sMon k hS s hs) := fun s hs => by
    apply (xA.isUnit.pow s).mul_right_cancel
    change x1 ^ s * (algebraMap A (Localization.Away xc) xc) ^ s =
      _ * (algebraMap A (Localization.Away xc) xc) ^ s
    rw [← mul_pow, hx1_xc, ← map_pow, ← map_pow, ← map_mul]; congr 1; apply Subtype.ext
    change (Polynomial.X ^ (c + 1)) ^ s = Polynomial.X ^ s * (Polynomial.X ^ c) ^ s
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  have hxu : IsUnit x1 := by
    refine IsUnit.of_mul_eq_one (x1 ^ (c - 1) * (xA⁻¹).val) ?_
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hc1, hxS c (hc c le_rfl)]
    exact IsUnit.mul_val_inv _
  let pTo : Polynomial k →+* Localization.Away xc :=
    Polynomial.eval₂RingHom (algebraMap k (Localization.Away xc)) x1
  have hpA : ∀ a : A, pTo a.1 = algebraMap A (Localization.Away xc) a := fun a => by
    have ha : a = ∑ s ∈ a.1.support.attach, algebraMap k A (a.1.coeff s.1) *
          sMon k hS s.1 (memSA a (Polynomial.mem_support_iff.mp s.2)) :=
      Subtype.ext (by
        conv_lhs => rw [a.1.as_sum_support_C_mul_X_pow, ← Finset.sum_attach a.1.support]
        rw [AddSubmonoidClass.coe_finsetSum]; rfl)
    conv_rhs => rw [ha]
    conv_lhs => rw [a.1.as_sum_support_C_mul_X_pow, ← Finset.sum_attach a.1.support]
    simp only [map_sum, map_mul, map_pow, pTo, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.eval₂_X]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hxS s.1 (memSA a (Polynomial.mem_support_iff.mp s.2))]; rfl
  have hpXu : IsUnit (pTo Polynomial.X) := by
    simpa only [pTo, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] using hxu
  let invFun : L →+* Localization.Away xc := IsLocalization.Away.lift Polynomial.X hpXu
  have hleft : invFun.comp toFun = RingHom.id (Localization.Away xc) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers xc) ?_
    ext a
    simp only [RingHom.comp_apply, RingHom.id_apply, toFun, invFun, IsLocalization.Away.lift_eq]
    change invFun (algebraMap (Polynomial k) L a.1) = _; rw [IsLocalization.Away.lift_eq, hpA a]
  have hright : toFun.comp invFun = RingHom.id L := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial k)) ?_
    refine Polynomial.ringHom_ext' ?_ ?_
    · ext r
      simp only [RingHom.comp_apply, RingHom.id_apply, invFun, pTo,
        IsLocalization.Away.lift_eq, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change toFun (algebraMap A (Localization.Away xc) (algebraMap k A r)) = _
      rw [IsLocalization.Away.lift_eq]; rfl
    · simp only [RingHom.comp_apply, RingHom.id_apply, invFun, pTo,
        IsLocalization.Away.lift_eq, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      apply hxcu.mul_right_cancel
      have htxc : sToL k hS xc = toFun (algebraMap A _ xc) :=
        (IsLocalization.Away.lift_eq (x := xc) hxcu xc).symm
      conv_lhs => rw [htxc]
      rw [← map_mul, hx1_xc, IsLocalization.Away.lift_eq]
      change algebraMap (Polynomial k) L (Polynomial.X ^ (c + 1)) =
        algebraMap (Polynomial k) L Polynomial.X * algebraMap (Polynomial k) L (Polynomial.X ^ c)
      rw [← map_mul, pow_succ']
  let _ := hX_mem
  exact AlgEquiv.ofRingEquiv (f :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun z => RingHom.congr_fun hleft z
      right_inv := fun z => RingHom.congr_fun hright z
      map_mul' := toFun.map_mul
      map_add' := toFun.map_add }) fun r => by
    change toFun (algebraMap A (Localization.Away xc) (algebraMap k A r)) = _
    rw [IsLocalization.Away.lift_eq]; rfl
private theorem sLEq_app (k : Type u) [CommRing k] {S : Set ℕ}
    (hS : IsNumericalSemigroup S) (c : ℕ) (hc1 : 1 ≤ c) (hc : ∀ s : ℕ, c ≤ s → s ∈ S)
    (a : semigroupSubalg k S hS) :
    sLEq k hS c hc1 hc
      (algebraMap _ (Localization.Away (sMon k hS c (hc c le_rfl))) a) =
      sToL k hS a :=
by
  let xc := sMon k hS c (hc c le_rfl)
  have hxc : IsUnit ((sToL k hS).toRingHom xc) := by
    change IsUnit (algebraMap (Polynomial k)
      (Localization.Away (Polynomial.X : Polynomial k)) (Polynomial.X ^ c))
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (Polynomial.X : Polynomial k)).pow c
  exact @IsLocalization.Away.lift_eq (semigroupSubalg k S hS) _
    (Localization.Away xc) _ _ (Localization.Away (Polynomial.X : Polynomial k)) _ xc _
    (sToL k hS).toRingHom hxc a
private theorem oiSToL (k : Type u) [CommRing k] {S : Set ℕ}
    (hS : IsNumericalSemigroup S) (c : ℕ) (hc1 : 1 ≤ c) (hc : ∀ s : ℕ, c ≤ s → s ∈ S) :
    let f := Spec.map (CommRingCat.ofHom (sToL k hS).toRingHom)
    ∃ h : IsOpenImmersion f, @Scheme.Hom.opensRange _ _ f h =
        PrimeSpectrum.basicOpen (sMon k hS c (hc c le_rfl)) := by
  intro f
  let xc := sMon k hS c (hc c le_rfl)
  let e := sLEq k hS c hc1 hc
  have hfac : f = Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away xc))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    refine congrArg (fun g => Spec.map (CommRingCat.ofHom g)) (RingHom.ext fun a => ?_)
    exact (sLEq_app k hS c hc1 hc a).symm
  have _ : IsIso (Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom)) :=
    ⟨Spec.map (CommRingCat.ofHom e.symm.toRingEquiv.toRingHom),
      by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
         have : e.toRingEquiv.toRingHom.comp e.symm.toRingEquiv.toRingHom = RingHom.id _ := by
           ext x; simp
         rw [this, CommRingCat.ofHom_id, Spec.map_id],
      by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
         have : e.symm.toRingEquiv.toRingHom.comp e.toRingEquiv.toRingHom = RingHom.id _ := by
           ext x; simp
         rw [this, CommRingCat.ofHom_id, Spec.map_id]⟩
  have _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away xc)))) :=
    IsOpenImmersion.of_isLocalization xc
  have hf : IsOpenImmersion f := by rw [hfac]; infer_instance
  refine ⟨hf, ?_⟩
  have hr : @Scheme.Hom.opensRange _ _ f hf =
      (Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away xc)))).opensRange :=
    Opens.ext (by
      change Set.range f = Set.range _
      rw [hfac, ← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange,
        Scheme.Hom.opensRange_comp_of_isIso])
  rw [hr]; exact Opens.ext (PrimeSpectrum.localization_away_comap_range (Localization.Away xc) xc)
private theorem saBOp (k : Type u) [Field k] {S : Set ℕ}
    (hS : IsNumericalSemigroup S) {s c : ℕ} (hs1 : 1 ≤ s) (hc1 : 1 ≤ c)
    (hs : s ∈ S) (hc : c ∈ S) :
    PrimeSpectrum.basicOpen (sMon k hS s hs) = PrimeSpectrum.basicOpen (sMon k hS c hc) := by
  have hpow : sMon k hS s hs ^ c = sMon k hS c hc ^ s := Subtype.ext (by
      change (Polynomial.X ^ s) ^ c = (Polynomial.X ^ c) ^ s
      rw [← pow_mul, ← pow_mul, mul_comm])
  ext P
  simp only [PrimeSpectrum.mem_basicOpen, SetLike.mem_coe]
  refine ⟨fun h hcP => h (P.isPrime.mem_of_pow_mem c
      (hpow.symm ▸ P.asIdeal.pow_mem_of_mem hcP s (by omega))),
    fun h hsP => h (P.isPrime.mem_of_pow_mem s
      (hpow ▸ P.asIdeal.pow_mem_of_mem hsP c (by omega)))⟩
private noncomputable def lU (k : Type u) [CommRing k] :
    (Localization.Away (Polynomial.X : Polynomial k))ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (Polynomial.X : Polynomial k)).unit
private theorem lU_val (k : Type u) [CommRing k] :
    (lU k).val =
      algebraMap (Polynomial k) (Localization.Away (Polynomial.X : Polynomial k)) Polynomial.X :=
  rfl
private noncomputable def lInv (k : Type u) [CommRing k] :
    Localization.Away (Polynomial.X : Polynomial k) →+*
      Localization.Away (Polynomial.X : Polynomial k) :=
  IsLocalization.Away.lift (S := Localization.Away (Polynomial.X : Polynomial k))
    (Polynomial.X : Polynomial k)
    (g := Polynomial.eval₂RingHom (algebraMap k _) ((lU k)⁻¹).val)
    (by simpa only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] using ((lU k)⁻¹).isUnit)
private theorem lInv_zpow (k : Type u) [CommRing k] (z : ℤ) :
    lInv k (((lU k) ^ z).val) = ((lU k) ^ (-z)).val := by
  have h1 : lInv k (lU k).val = ((lU k)⁻¹).val := by
    rw [lU_val, lInv, IsLocalization.Away.lift_eq (x := (Polynomial.X : Polynomial k)),
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  let u1 : (Localization.Away (Polynomial.X : Polynomial k))ˣ :=
    Units.map (lInv k).toMonoidHom (lU k)
  have hu1 : u1 = (lU k)⁻¹ := Units.ext h1
  have hz : Units.map (lInv k).toMonoidHom (lU k ^ z) = (lU k) ^ (-z) := by
    rw [map_zpow]; change u1 ^ z = _; rw [hu1, inv_zpow, zpow_neg]
  exact congrArg Units.val hz
private theorem lInv_C (k : Type u) [CommRing k] (r : k) :
    lInv k (algebraMap k _ r) = algebraMap k _ r := by
  change lInv k (algebraMap (Polynomial k) _ (Polynomial.C r)) = _
  rw [lInv, IsLocalization.Away.lift_eq (x := (Polynomial.X : Polynomial k)),
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
private theorem lInv_inv (k : Type u) [CommRing k] :
    (lInv k).comp (lInv k) = RingHom.id _ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial k)) ?_
  refine Polynomial.ringHom_ext' ?_ ?_
  · ext r
    change lInv k (lInv k (algebraMap k _ r)) = algebraMap k _ r; rw [lInv_C, lInv_C]
  · simp only [RingHom.comp_apply, RingHom.id_apply, ← lU_val]
    simpa only [zpow_one, neg_neg] using (congrArg (lInv k) (lInv_zpow k 1)).trans
        (lInv_zpow k (-1))
private theorem lPoly (k : Type u) [CommRing k] (m : ℕ) (p q : Polynomial k) :
    algebraMap (Polynomial k) (Localization.Away (Polynomial.X : Polynomial k)) p =
      ((lU k) ^ (m : ℤ)).val * lInv k (algebraMap (Polynomial k) _ q) ↔
    (∀ j : ℕ, m < j → p.coeff j = 0) ∧
    (∀ l : ℕ, m < l → q.coeff l = 0) ∧
    (∀ j : ℕ, j ≤ m → q.coeff (m - j) = p.coeff j) := by
  let L := Localization.Away (Polynomial.X : Polynomial k)
  let d : ℕ := max m q.natDegree
  have hXr : ∀ a b : Polynomial k,
      algebraMap (Polynomial k) L a = algebraMap (Polynomial k) L b → a = b := fun a b hab => by
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      (IsLocalization.eq_iff_exists (Submonoid.powers (Polynomial.X : Polynomial k)) L).mp hab
    have hcoeff : ∀ i, a.coeff i = b.coeff i := fun i => by
      have := congrArg (fun f : Polynomial k => f.coeff (i + n)) hn
      simpa only [mul_comm (Polynomial.X ^ n), Polynomial.coeff_mul_X_pow] using this
    exact Polynomial.ext hcoeff
  have him : ((lU k) ^ (d : ℤ)).val * lInv k (algebraMap (Polynomial k) L q) =
      algebraMap (Polynomial k) L
        (∑ l ∈ Finset.range (d + 1), Polynomial.C (q.coeff l) * Polynomial.X ^ (d - l)) := by
    have hq : q = ∑ l ∈ Finset.range (d + 1), Polynomial.C (q.coeff l) * Polynomial.X ^ l :=
      (q.as_sum_range' (d + 1) (Nat.lt_succ_of_le (le_max_right m q.natDegree))).trans
        (Finset.sum_congr rfl fun l _ => Polynomial.C_mul_X_pow_eq_monomial.symm)
    conv_lhs => rw [hq]
    simp only [map_sum, map_mul, map_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hld : l ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hC : lInv k (algebraMap (Polynomial k) L (Polynomial.C (q.coeff l))) =
        algebraMap (Polynomial k) L (Polynomial.C (q.coeff l)) := lInv_C k _
    have hX : lInv k (algebraMap (Polynomial k) L Polynomial.X) = ((lU k) ^ (-1 : ℤ)).val := by
      rw [← lU_val]; simpa only [zpow_one] using lInv_zpow k 1
    rw [hC, hX]
    have hunit : ((lU k) ^ (d : ℤ)).val * (((lU k) ^ (-1 : ℤ)).val ^ l) =
        algebraMap (Polynomial k) L (Polynomial.X ^ (d - l)) := by
      have : ((lU k) ^ (d : ℤ)) * ((lU k) ^ (-1 : ℤ)) ^ l = (lU k) ^ ((d - l : ℕ) : ℤ) := by
        rw [← zpow_natCast, ← zpow_mul, ← zpow_add]; congr 1; omega
      have hv := congrArg Units.val this
      conv_lhs at hv => rw [Units.val_mul, Units.val_pow_eq_pow_val]
      conv_rhs at hv => rw [zpow_natCast, Units.val_pow_eq_pow_val, lU_val, ← map_pow]
      exact hv
    calc ((lU k) ^ (d : ℤ)).val * (algebraMap (Polynomial k) L (Polynomial.C (q.coeff l)) *
            ((lU k) ^ (-1 : ℤ)).val ^ l)
        = algebraMap (Polynomial k) L (Polynomial.C (q.coeff l)) *
          (((lU k) ^ (d : ℤ)).val * ((lU k) ^ (-1 : ℤ)).val ^ l) := by ring
      _ = _ := by rw [hunit, map_pow]
  have hequiv : (algebraMap (Polynomial k) L p =
      ((lU k) ^ (m : ℤ)).val * lInv k (algebraMap (Polynomial k) L q)) ↔
      p * Polynomial.X ^ (d - m) =
        ∑ l ∈ Finset.range (d + 1), Polynomial.C (q.coeff l) * Polynomial.X ^ (d - l) := by
    have hmd : m ≤ d := le_max_left m q.natDegree
    have hdm : ((lU k) ^ ((d - m : ℕ) : ℤ)).val * ((lU k) ^ (m : ℤ)).val =
        ((lU k) ^ (d : ℤ)).val := by
      have : (lU k) ^ ((d - m : ℕ) : ℤ) * (lU k) ^ (m : ℤ) =
          (lU k) ^ (d : ℤ) := by rw [← zpow_add]; congr 1; omega
      exact congrArg Units.val this
    constructor
    · intro h
      apply hXr
      rw [map_mul, map_pow, h, mul_comm _ (algebraMap (Polynomial k) L Polynomial.X ^ (d - m)),
        ← lU_val, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← mul_assoc, hdm, him]
    · intro h
      apply ((lU k) ^ ((d - m : ℕ) : ℤ)).isUnit.mul_left_cancel
      rw [← mul_assoc, hdm, him, ← h, map_mul, map_pow, mul_comm, ← lU_val,
        ← Units.val_pow_eq_pow_val, ← zpow_natCast]
  rw [hequiv]
  have hrc : ∀ i : ℕ,
      (∑ l ∈ Finset.range (d + 1), Polynomial.C (q.coeff l) * Polynomial.X ^ (d - l)).coeff i =
        if i ≤ d then q.coeff (d - i) else 0 := fun i => by
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    by_cases hid : i ≤ d
    · rw [if_pos hid, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr
        (show d - i < d + 1 by omega))]
      have h0 : ∑ l ∈ (Finset.range (d + 1)).erase (d - i),
          (if i = d - l then q.coeff l else 0) = 0 :=
        Finset.sum_eq_zero fun l hl => if_neg (by
          have h1 := (Finset.mem_erase.mp hl).1
          have h2 := Finset.mem_range.mp (Finset.mem_erase.mp hl).2
          omega)
      rw [if_pos (by omega), h0, add_zero]
    · rw [if_neg hid]
      exact Finset.sum_eq_zero fun l _ => if_neg (by omega)
  have hlc : ∀ i : ℕ, (p * Polynomial.X ^ (d - m)).coeff i =
      if d - m ≤ i then p.coeff (i - (d - m)) else 0 :=
    fun i => Polynomial.coeff_mul_X_pow' p (d - m) i
  have hmd : m ≤ d := le_max_left m q.natDegree
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun l hl => ?_, fun j hj => ?_⟩
    · have hc := congrArg (fun f : Polynomial k => f.coeff (j + (d - m))) h
      rw [hlc, hrc, if_pos (by omega), if_neg (by omega)] at hc
      simpa only [Nat.add_sub_cancel] using hc
    · by_cases hld : l ≤ d
      · have hc := congrArg (fun f : Polynomial k => f.coeff (d - l)) h
        rw [hlc, hrc, if_neg (by omega), if_pos (by omega), show d - (d - l) = l by omega] at hc
        exact hc.symm
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (le_max_right m q.natDegree) (Nat.lt_of_not_ge hld))
    · have hc := congrArg (fun f : Polynomial k => f.coeff (j + (d - m))) h
      rw [hlc, hrc, if_pos (by omega), if_pos (by omega),
        Nat.add_sub_cancel, show d - (j + (d - m)) = m - j by omega] at hc
      exact hc.symm
  · rintro ⟨hp_hi, hq_hi, hmatch⟩
    ext i
    rw [hlc, hrc]
    by_cases h1 : d - m ≤ i
    · rw [if_pos h1]
      by_cases h2 : i ≤ d
      · rw [if_pos h2, show d - i = m - (i - (d - m)) by omega, hmatch (i - (d - m)) (by omega)]
      · rw [if_neg h2]; exact hp_hi (i - (d - m)) (by omega)
    · rw [if_neg h1]
      by_cases h2 : i ≤ d
      · rw [if_pos h2]; exact (hq_hi (d - i) (by omega)).symm
      · rw [if_neg h2]
private theorem intTop {M : AddSubmonoid ℤ}
    {P Q : ℕ} (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hPM : (P : ℤ) ∈ M) (hQM : -(Q : ℤ) ∈ M)
    {u₁ u₂ : ℤ} (hu₁ : u₁ ∈ M) (hu₂ : u₂ ∈ M) (hdiff : u₁ - u₂ = 1) :
    (1 : ℤ) ∈ M ∧ (-1 : ℤ) ∈ M := by
  let k : ℕ := (-u₂).toNat + 1
  have ha_pos : 1 ≤ u₂ + (k : ℤ) * (P : ℤ) := by
    have hk : 1 - u₂ ≤ (k : ℤ) := by dsimp only [k]; omega
    have h1 : (k : ℤ) ≤ (k : ℤ) * (P : ℤ) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ P by omega) (Nat.cast_nonneg k)
    omega
  let a : ℕ := (u₂ + (k : ℤ) * (P : ℤ)).toNat
  have ha_eq : (a : ℤ) = u₂ + (k : ℤ) * (P : ℤ) := Int.toNat_of_nonneg (by omega)
  have ha1 : 1 ≤ a := by omega
  have haM : (a : ℤ) ∈ M := by
    rw [ha_eq]; exact M.add_mem hu₂ (by simpa only [nsmul_eq_mul] using M.nsmul_mem hPM k)
  have ha1M : ((a + 1 : ℕ) : ℤ) ∈ M := by
    have : ((a + 1 : ℕ) : ℤ) = u₁ + (k : ℤ) * (P : ℤ) := by push_cast; omega
    rw [this]; exact M.add_mem hu₁ (by simpa only [nsmul_eq_mul] using M.nsmul_mem hPM k)
  let SM : Set ℕ := {n : ℕ | (n : ℤ) ∈ M}
  have hsub : nsClose ({a, a + 1} : Set ℕ) ⊆ SM :=
    nsClose_subset_of_subset M.zero_mem (fun x hx y hy => by
      change ((x + y : ℕ) : ℤ) ∈ M; push_cast; exact M.add_mem hx hy)
      (by rintro n (rfl | rfl); exacts [haM, ha1M])
  have hfin : (nsClose ({a, a + 1} : Set ℕ))ᶜ.Finite :=
    (isNumericalSemigroup_of_coprime_pair (G := {a, a + 1}) (p := a) (by omega)
      (nsClose_sub (Or.inl rfl)) (nsClose_sub (Or.inr rfl))).2.2
  obtain ⟨C, hC⟩ := ns_exists_conductor hfin
  let r : ℕ := C + 2
  have hpos_mem : ((r * Q + 1 : ℕ) : ℤ) ∈ M :=
    hsub (hC (r * Q + 1) (by have : r ≤ r * Q := Nat.le_mul_of_pos_right r hQ; omega))
  have hneg_mem : ((r * Q - 1 : ℕ) : ℤ) ∈ M :=
    hsub (hC (r * Q - 1) (by have : r ≤ r * Q := Nat.le_mul_of_pos_right r hQ; omega))
  have hrQ : r • (-(Q : ℤ)) ∈ M := M.nsmul_mem hQM r
  have hrQ1 : 1 ≤ r * Q := Nat.mul_pos (by omega) hQ
  refine ⟨?_, ?_⟩
  · have : (1 : ℤ) = ((r * Q + 1 : ℕ) : ℤ) + r • (-(Q : ℤ)) := by
      simp only [nsmul_eq_mul]; push_cast; ring
    rw [this]; exact M.add_mem hpos_mem hrQ
  · have : (-1 : ℤ) = ((r * Q - 1 : ℕ) : ℤ) + r • (-(Q : ℤ)) := by
      simp only [nsmul_eq_mul, Nat.cast_sub hrQ1]; push_cast; ring
    rw [this]; exact M.add_mem hneg_mem hrQ
private theorem mgDet (k : Type u) [Field k] {S : Set ℕ}
    (hS : IsNumericalSemigroup S) {g : ℕ} (hg : g ∈ nsMinGen S)
    {w w₀ : semigroupSubalg k S hS} (hw : w.1.coeff 0 ≠ 0) (hw₀ : w₀.1.coeff 0 ≠ 0)
    {ι : Type*} (Φ : MvPolynomial ι k →+* Localization.Away w)
    (hC : ∀ r : k, Φ (MvPolynomial.C r) = algebraMap k _ r)
    (sX : ι → semigroupSubalg k S hS)
    (hX : ∀ l : ι, Φ (MvPolynomial.X l) * algebraMap _ _ w₀ = algebraMap _ _ (sX l))
    (hhit : ∃ (P : MvPolynomial ι k) (u : Localization.Away w),
      IsUnit u ∧ Φ P = algebraMap _ _ (sMon k hS g hg.1) * u) :
    w₀.1.coeff g ≠ 0 ∨ ∃ l : ι, (sX l).1.coeff g ≠ 0 := by
  let A := semigroupSubalg k S hS
  let B := Localization.Away w
  let evA : A →+* k := sEv0 k hS
  have hw_u : IsUnit (evA w) := IsUnit.mk0 (w.1.coeff 0) hw
  let ev : B →+* k := IsLocalization.Away.lift w hw_u
  have hev_alg : ∀ a : A, ev (algebraMap A B a) = a.1.coeff 0 :=
    fun a => IsLocalization.Away.lift_eq (x := w) hw_u a
  have hpow0 : ∀ (a : A) (n : ℕ), (a ^ n).1.coeff 0 = (a.1.coeff 0) ^ n :=
    fun a n => map_pow evA a n
  have hmul_g : ∀ a b : A, (a * b).1.coeff g =
      a.1.coeff 0 * b.1.coeff g + a.1.coeff g * b.1.coeff 0 := fun a b => by
    change (a.1 * b.1).coeff g = _; rw [Polynomial.coeff_mul]
    have hg0 : 0 < g := hg.2.1
    have h0g : ((0, g) : ℕ × ℕ) ∈ Finset.antidiagonal g := Finset.mem_antidiagonal.mpr (zero_add g)
    have hg0_mem : ((g, 0) : ℕ × ℕ) ∈ (Finset.antidiagonal g).erase (0, g) :=
      Finset.mem_erase.mpr ⟨fun h => Nat.ne_of_gt hg0 (congrArg Prod.fst h),
        Finset.mem_antidiagonal.mpr (add_zero g)⟩
    rw [← Finset.add_sum_erase _ _ h0g, ← Finset.add_sum_erase _ _ hg0_mem,
      Finset.sum_eq_zero fun pq hpq => ?_, add_zero]
    have hne1 : pq ≠ (g, 0) := (Finset.mem_erase.mp hpq).1
    have hne2 : pq ≠ (0, g) := (Finset.mem_erase.mp (Finset.mem_erase.mp hpq).2).1
    have hsum : pq.1 + pq.2 = g :=
      Finset.mem_antidiagonal.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hpq).2).2
    have h1 : 0 < pq.1 := Nat.pos_of_ne_zero fun h0 => hne2 (Prod.ext h0 (by omega))
    have h2 : 0 < pq.2 := Nat.pos_of_ne_zero fun h0 => hne1 (Prod.ext (by omega) h0)
    by_contra hmul_ne
    exact hg.2.2 pq.1 (memSA a (left_ne_zero_of_mul hmul_ne))
      pq.2 (memSA b (right_ne_zero_of_mul hmul_ne)) h1 h2 hsum
  choose eOf heOf using fun z : B => (IsLocalization.sec (Submonoid.powers w) z).2.2
  let D : B → k := fun z => ((IsLocalization.sec (Submonoid.powers w) z).1.1.coeff g -
      ev z * (w ^ eOf z).1.coeff g) * ((w.1.coeff 0) ^ eOf z)⁻¹
  have hD_eq : ∀ (z : B) (a : A) (n : ℕ), z * algebraMap A B (w ^ n) = algebraMap A B a →
      D z = (a.1.coeff g - ev z * (w ^ n).1.coeff g) * ((w.1.coeff 0) ^ n)⁻¹ :=
    fun z a n hza => by
      have hform : ∀ (a₁ a₂ : A) (n₁ n₂ : ℕ), z * algebraMap A B (w ^ n₁) = algebraMap A B a₁ →
          z * algebraMap A B (w ^ n₂) = algebraMap A B a₂ →
          (a₁.1.coeff g - ev z * (w ^ n₁).1.coeff g) * ((w.1.coeff 0) ^ n₁)⁻¹ =
          (a₂.1.coeff g - ev z * (w ^ n₂).1.coeff g) * ((w.1.coeff 0) ^ n₂)⁻¹ :=
        fun a₁ a₂ n₁ n₂ h1 h2 => by
          have halg : algebraMap A B (a₁ * w ^ n₂) = algebraMap A B (a₂ * w ^ n₁) := by
            rw [map_mul, map_mul, ← h1, ← h2]; ring
          obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers w) B).mp halg
          have hev1 : a₁.1.coeff 0 = ev z * (w.1.coeff 0) ^ n₁ := by
            have := congrArg ev h1; rw [map_mul, hev_alg, hev_alg, hpow0] at this; exact this.symm
          have hev2 : a₂.1.coeff 0 = ev z * (w.1.coeff 0) ^ n₂ := by
            have := congrArg ev h2; rw [map_mul, hev_alg, hev_alg, hpow0] at this; exact this.symm
          have hcg := congrArg (fun x : A => x.1.coeff g) hm
          dsimp only at hcg
          rw [hmul_g, hmul_g, hmul_g, hmul_g,
            show (a₁ * w ^ n₂).1.coeff 0 = a₁.1.coeff 0 * (w.1.coeff 0) ^ n₂ from
              (map_mul evA a₁ (w ^ n₂)).trans (congrArg _ (hpow0 w n₂)),
            show (a₂ * w ^ n₁).1.coeff 0 = a₂.1.coeff 0 * (w.1.coeff 0) ^ n₁ from
              (map_mul evA a₂ (w ^ n₁)).trans (congrArg _ (hpow0 w n₁)),
            hpow0 w m, hpow0 w n₁, hpow0 w n₂, hev1, hev2] at hcg
          have hw1 : (w.1.coeff 0) ^ n₁ ≠ 0 := pow_ne_zero n₁ hw
          have hw2 : (w.1.coeff 0) ^ n₂ ≠ 0 := pow_ne_zero n₂ hw
          have hwm : (w.1.coeff 0) ^ m ≠ 0 := pow_ne_zero m hw
          have hsub : (a₁.1.coeff g - ev z * (w ^ n₁).1.coeff g) * (w.1.coeff 0) ^ n₂ =
              (a₂.1.coeff g - ev z * (w ^ n₂).1.coeff g) * (w.1.coeff 0) ^ n₁ :=
            mul_right_cancel₀ hwm (by linear_combination hcg)
          field_simp [hw1, hw2]
          linear_combination hsub
      refine hform _ a (eOf z) n ?_ hza
      rw [show w ^ eOf z = (IsLocalization.sec (Submonoid.powers w) z).2.1 from heOf z]
      exact (mul_comm _ _).trans (IsLocalization.sec_spec' (Submonoid.powers w) z).symm
  clear_value ev D; clear eOf heOf
  have hD_alg : ∀ a : A, D (algebraMap A B a) = a.1.coeff g := fun a => by
    have h1 : algebraMap A B a * algebraMap A B (w ^ 0) = algebraMap A B a := by
      rw [pow_zero, map_one, mul_one]
    rw [hD_eq _ a 0 h1, pow_zero, pow_zero, inv_one, mul_one, show (1 : A).1.coeff g = 0 from
        Polynomial.coeff_one.trans (if_neg (Nat.ne_of_gt hg.2.1)),
      mul_zero, sub_zero]
  have hD_add : ∀ z₁ z₂ : B, D (z₁ + z₂) = D z₁ + D z₂ := fun z₁ z₂ => by
    obtain ⟨⟨a₁, ⟨_, n₁, rfl⟩⟩, h1⟩ := IsLocalization.surj (Submonoid.powers w) z₁
    obtain ⟨⟨a₂, ⟨_, n₂, rfl⟩⟩, h2⟩ := IsLocalization.surj (Submonoid.powers w) z₂
    have h12 : (z₁ + z₂) * algebraMap A B (w ^ (n₁ + n₂)) =
        algebraMap A B (a₁ * w ^ n₂ + a₂ * w ^ n₁) := by
      rw [pow_add, map_mul, map_add, map_mul, map_mul, ← h1, ← h2]; ring
    rw [hD_eq z₁ a₁ n₁ h1, hD_eq z₂ a₂ n₂ h2, hD_eq (z₁ + z₂) _ (n₁ + n₂) h12]
    have hev1 : a₁.1.coeff 0 = ev z₁ * (w.1.coeff 0) ^ n₁ := by
      have := congrArg ev h1; rw [map_mul, hev_alg, hev_alg, hpow0] at this; exact this.symm
    have hev2 : a₂.1.coeff 0 = ev z₂ * (w.1.coeff 0) ^ n₂ := by
      have := congrArg ev h2; rw [map_mul, hev_alg, hev_alg, hpow0] at this; exact this.symm
    have hc_add : (a₁ * w ^ n₂ + a₂ * w ^ n₁).1.coeff g =
        (a₁ * w ^ n₂).1.coeff g + (a₂ * w ^ n₁).1.coeff g := Polynomial.coeff_add _ _ g
    rw [hc_add, hmul_g, hmul_g, pow_add w n₁ n₂, hmul_g, hpow0, hpow0, hev1, hev2, map_add,
      pow_add (w.1.coeff 0) n₁ n₂]
    have hw1 : (w.1.coeff 0) ^ n₁ ≠ 0 := pow_ne_zero n₁ hw
    have hw2 : (w.1.coeff 0) ^ n₂ ≠ 0 := pow_ne_zero n₂ hw
    field_simp [hw1, hw2]; ring
  have hD_mul : ∀ z₁ z₂ : B, D (z₁ * z₂) = ev z₁ * D z₂ + D z₁ * ev z₂ := fun z₁ z₂ => by
    obtain ⟨⟨a₁, ⟨_, n₁, rfl⟩⟩, h1⟩ := IsLocalization.surj (Submonoid.powers w) z₁
    obtain ⟨⟨a₂, ⟨_, n₂, rfl⟩⟩, h2⟩ := IsLocalization.surj (Submonoid.powers w) z₂
    have h12 : (z₁ * z₂) * algebraMap A B (w ^ (n₁ + n₂)) = algebraMap A B (a₁ * a₂) := by
      rw [pow_add, map_mul, map_mul, ← h1, ← h2]; ring
    rw [hD_eq z₁ a₁ n₁ h1, hD_eq z₂ a₂ n₂ h2, hD_eq (z₁ * z₂) _ (n₁ + n₂) h12]
    have hev1 : a₁.1.coeff 0 = ev z₁ * (w.1.coeff 0) ^ n₁ := by
      have := congrArg ev h1; rw [map_mul, hev_alg, hev_alg, hpow0] at this; exact this.symm
    have hev2 : a₂.1.coeff 0 = ev z₂ * (w.1.coeff 0) ^ n₂ := by
      have := congrArg ev h2; rw [map_mul, hev_alg, hev_alg, hpow0] at this; exact this.symm
    rw [hmul_g a₁ a₂, pow_add w n₁ n₂, hmul_g, hpow0, hpow0, hev1, hev2, map_mul,
      pow_add (w.1.coeff 0) n₁ n₂]
    have hw1 : (w.1.coeff 0) ^ n₁ ≠ 0 := pow_ne_zero n₁ hw
    have hw2 : (w.1.coeff 0) ^ n₂ ≠ 0 := pow_ne_zero n₂ hw
    field_simp [hw1, hw2]; ring
  by_contra hnor
  have hw₀_g : w₀.1.coeff g = 0 := Classical.not_not.mp fun h => hnor (Or.inl h)
  have hsX_g : ∀ l : ι, (sX l).1.coeff g = 0 := fun l =>
    Classical.not_not.mp fun h => hnor (Or.inr ⟨l, h⟩)
  have hDX : ∀ l : ι, D (Φ (MvPolynomial.X l)) = 0 := fun l => by
    have hm := congrArg D (hX l)
    rw [hD_mul, hD_alg, hD_alg, hw₀_g, hsX_g l, hev_alg, mul_zero, zero_add] at hm
    exact (mul_eq_zero.mp hm).resolve_right hw₀
  have hD_all : ∀ P : MvPolynomial ι k, D (Φ P) = 0 := fun P =>
    @MvPolynomial.induction_on k _ _ (fun P => D (Φ P) = 0) P
      (fun r => by
        rw [hC r]
        exact (hD_alg (algebraMap k A r)).trans
          (Polynomial.coeff_C.trans (if_neg (Nat.ne_of_gt hg.2.1))))
      (fun P Q hP hQ => by rw [map_add, hD_add, hP, hQ, add_zero])
      (fun P l hP => by rw [map_mul, hD_mul, hP, hDX l, mul_zero, zero_mul, add_zero])
  obtain ⟨P, u, hu, hPu⟩ := hhit
  have hDP := hD_all P
  rw [hPu, hD_mul, hev_alg, hD_alg] at hDP
  have hg_c0 : (sMon k hS g hg.1).1.coeff 0 = 0 :=
    (Polynomial.coeff_X_pow g 0).trans (if_neg (Nat.ne_of_gt hg.2.1).symm)
  have hg_cg : (sMon k hS g hg.1).1.coeff g = 1 := (Polynomial.coeff_X_pow g g).trans (if_pos rfl)
  rw [hg_c0, hg_cg, zero_mul, one_mul, zero_add] at hDP; exact (hu.map ev).ne_zero hDP
private theorem mgCh (k : Type u) [Field k] {S : Set ℕ}
    (hS : IsNumericalSemigroup S) {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    {N : ℕ} (ι : X ⟶ projectiveSpace k N) [IsClosedImmersion ι]
    (hιp : ι ≫ projectiveSpaceToSpec k N = p)
    {Ub : X.Opens} (hUb : IsAffineOpen Ub) (eb : Γ(X, Ub) ≃+* semigroupSubalg k S hS)
    (hCb : ∀ r : k, eb (xRes le_top (p.appTop ((Scheme.ΓSpecIso (.of k)).inv r))) =
      algebraMap k (semigroupSubalg k S hS) r)
    {Pt : X} (hPt_U : Pt ∈ Ub)
    (hPtb : ∀ f : Γ(X, Ub), Pt ∈ X.basicOpen f ↔ (eb f).1.coeff 0 ≠ 0)
    (l₀ : Fin (N + 1)) (hPt_l₀ : Pt ∈ ι ⁻¹ᵁ projChart k N l₀)
    (sb : Fin (N + 1) → Γ(X, Ub))
    (hratio : ∀ l : Fin (N + 1), xRes (inf_le_left : Ub ⊓ (ι ⁻¹ᵁ projChart k N l₀) ≤ Ub) (sb l₀) *
        xRes inf_le_right (ι.app (projChart k N l₀) (projRatioSec k N l l₀ le_rfl)) =
      xRes inf_le_left (sb l))
    (hw0n : (eb (sb l₀)).1.coeff 0 ≠ 0)
    {g : ℕ} (hg : g ∈ nsMinGen S) :
    ∃ l : Fin (N + 1), (eb (sb l)).1.coeff g ≠ 0 := by
  let A := semigroupSubalg k S hS
  let Vl₀ : X.Opens := ι ⁻¹ᵁ projChart k N l₀
  let _ : IsOpenImmersion (projChartPolyι k N l₀) := isOpenImmersion_projChartPolyι k N l₀
  have hP_aff : IsAffineOpen (projChart k N l₀) :=
    opensRange_projChartPolyι k N l₀ ▸ isAffineOpen_opensRange (projChartPolyι k N l₀)
  have hV_aff : IsAffineOpen Vl₀ := hP_aff.preimage ι
  have hι_surj : Function.Surjective (ι.app (projChart k N l₀)) :=
    ι.app_surjective (projChart k N l₀) hP_aff
  obtain ⟨h, hh_le, hPt_h⟩ :=
    hV_aff.exists_basicOpen_le (⟨Pt, ⟨hPt_U, hPt_l₀⟩⟩ : (Ub ⊓ Vl₀ : X.Opens)) hPt_l₀
  have _ : IsLocalization.Away h Γ(X, X.basicOpen h) := hV_aff.isLocalization_basicOpen h
  obtain ⟨⟨rV, ⟨_, K, rfl⟩⟩, hrV⟩ := IsLocalization.surj (Submonoid.powers h)
    (xRes (hh_le.trans inf_le_left) (eb.symm (sMon k hS g hg.1)))
  obtain ⟨w, hw_le, hPt_w⟩ :=
    hUb.exists_basicOpen_le (⟨Pt, hPt_h⟩ : (X.basicOpen h : X.Opens)) hPt_U
  have hw_ne : (eb w).1.coeff 0 ≠ 0 := (hPtb w).mp hPt_w
  have _ : IsLocalization.Away w Γ(X, X.basicOpen w) := hUb.isLocalization_basicOpen w
  have hmp : Submonoid.map eb.toMonoidHom (Submonoid.powers w) = Submonoid.powers (eb w) := by
    ext z; simp only [Submonoid.mem_map, Submonoid.mem_powers_iff]
    exact ⟨fun ⟨_, ⟨n, rfl⟩, h⟩ => ⟨n, (map_pow eb w n).symm.trans h⟩,
      fun ⟨n, h⟩ => ⟨w ^ n, ⟨n, rfl⟩, (map_pow eb w n).trans h⟩⟩
  let eLoc : Γ(X, X.basicOpen w) ≃+* Localization.Away (eb w) :=
    IsLocalization.ringEquivOfRingEquiv (Γ(X, X.basicOpen w)) (Localization.Away (eb w))
      eb hmp
  have heLa : ∀ f : Γ(X, Ub),
      eLoc (xRes (X.basicOpen_le w) f) = algebraMap A (Localization.Away (eb w)) (eb f) :=
    fun f => IsLocalization.ringEquivOfRingEquiv_eq hmp f
  let _ : IsOpenImmersion (projChartPolyι k N l₀) := isOpenImmersion_projChartPolyι k N l₀
  have _ : IsIso ((projChartPolyι k N l₀).app (projChart k N l₀)) :=
    (projChartPolyι k N l₀).isIso_app (projChart k N l₀)
      (le_of_eq (opensRange_projChartPolyι k N l₀).symm)
  have htopP : (projChartPolyι k N l₀) ⁻¹ᵁ projChart k N l₀ = ⊤ :=
    top_le_iff.mp fun y _ => (opensRange_projChartPolyι k N l₀) ▸ ⟨y, rfl⟩
  let ePoly : MvPolynomial {l : Fin (N + 1) // l ≠ l₀} k ≃+*
      Γ(projectiveSpace k N, projChart k N l₀) :=
    (asIso ((projChartPolyι k N l₀).app (projChart k N l₀)) ≪≫
      specOpenEqTopIso (MvPolynomial {l : Fin (N + 1) // l ≠ l₀} k)
        htopP).commRingCatIsoToRingEquiv.symm
  have hw_V : X.basicOpen w ≤ Vl₀ := hw_le.trans (X.basicOpen_le h)
  let Φ : MvPolynomial {l : Fin (N + 1) // l ≠ l₀} k →+* Localization.Away (eb w) :=
    eLoc.toRingHom.comp ((xRes hw_V).comp ((ι.app (projChart k N l₀)).hom.comp ePoly.toRingHom))
  have hΦ_C : ∀ r : k, Φ (MvPolynomial.C r) = algebraMap k _ r := fun r => by
    dsimp only [Φ, RingHom.comp_apply]
    have h1 : ePoly (MvPolynomial.C r) =
        xRes le_top ((projectiveSpaceToSpec k N).appTop ((Scheme.ΓSpecIso (.of k)).inv r)) := by
      apply ePoly.symm.injective; rw [ePoly.symm_apply_apply]
      have hn : (Spec (.of (MvPolynomial {l : Fin (N + 1) // l ≠ l₀} k))).presheaf.map
          (eqToHom htopP.symm).op
          ((projChartPolyι k N l₀).app (projChart k N l₀) (xRes le_top
            ((projectiveSpaceToSpec k N).appTop ((Scheme.ΓSpecIso (.of k)).inv r)))) =
          (projChartPolyι k N l₀ ≫ projectiveSpaceToSpec k N).appTop
            ((Scheme.ΓSpecIso (.of k)).inv r) := by
        have hnat := ConcreteCategory.congr_hom
          ((projChartPolyι k N l₀).naturality (homOfLE (le_top : projChart k N l₀ ≤ ⊤)).op)
          ((projectiveSpaceToSpec k N).appTop ((Scheme.ΓSpecIso (.of k)).inv r))
        refine (congrArg ((Spec (.of _)).presheaf.map (eqToHom htopP.symm).op) hnat).trans ?_
        let m₁ := ((Opens.map (projChartPolyι k N l₀).base).map
          (homOfLE (le_top : projChart k N l₀ ≤ ⊤))).op
        let m₂ := (eqToHom htopP.symm).op
        refine (ConcreteCategory.congr_hom ((Spec (.of _)).presheaf.map_comp m₁ m₂).symm _).trans ?_
        exact (congrArg (fun g => (Spec (.of _)).presheaf.map g _)
          (Subsingleton.elim (m₁ ≫ m₂) (𝟙 (op ⊤)))).trans
          (ConcreteCategory.congr_hom ((Spec (.of _)).presheaf.map_id _) _)
      symm; refine (congrArg (Scheme.ΓSpecIso (.of _)).hom hn).trans ?_
      rw [projChartPolyι_toSpec, specMap_appTop_ΓSpecIso_inv, Iso.inv_hom_id_apply]
    have h2 : ι.app (projChart k N l₀) (ePoly (MvPolynomial.C r)) =
        xRes le_top (p.appTop ((Scheme.ΓSpecIso (.of k)).inv r)) := by
      rw [h1, ← hιp]
      exact ConcreteCategory.congr_hom (ι.naturality (homOfLE le_top).op)
        ((projectiveSpaceToSpec k N).appTop ((Scheme.ΓSpecIso (.of k)).inv r))
    change eLoc (xRes hw_V (ι.app _ (ePoly (MvPolynomial.C r)))) = _
    rw [h2, xRes_comp, show xRes (hw_V.trans le_top) _ =
      xRes (X.basicOpen_le w) (xRes (le_top : Ub ≤ ⊤) _) from (xRes_comp _ _ _).symm,
      heLa, hCb]; rfl
  have hΦ_X : ∀ l : {l : Fin (N + 1) // l ≠ l₀},
      Φ (MvPolynomial.X l) * algebraMap A _ (eb (sb l₀)) = algebraMap A _ (eb (sb l.1)) :=
    fun l => by
      have heX : ePoly (MvPolynomial.X l) = projRatioSec k N l.1 l₀ le_rfl := by
        apply ePoly.symm.injective; rw [ePoly.symm_apply_apply]
        exact (projChartPolyι_app_ratio k N l₀ l).symm
      change eLoc (xRes hw_V (ι.app _ (ePoly (MvPolynomial.X l)))) * _ = _
      rw [heX, mul_comm, ← heLa (sb l₀), ← heLa (sb l.1), ← map_mul]; congr 1
      simpa only [map_mul, xRes_comp] using
        congrArg (xRes (le_inf (X.basicOpen_le w) hw_V)) (hratio l.1)
  obtain ⟨Pr, hPr⟩ := (hι_surj.comp ePoly.surjective) rV
  obtain ⟨Ph, hPh⟩ := (hι_surj.comp ePoly.surjective) h
  dsimp only [Function.comp_apply] at hPr hPh
  have hh_unit : IsUnit (Φ Ph) := by
    dsimp only [Φ, RingHom.comp_apply]; change IsUnit (eLoc (xRes hw_V (ι.app _ (ePoly Ph))))
    rw [hPh, show xRes hw_V h = xRes hw_le (xRes (X.basicOpen_le h) h) from (xRes_comp _ _ _).symm]
    exact ((IsLocalization.map_units Γ(X, X.basicOpen h)
      (⟨h, 1, pow_one h⟩ : Submonoid.powers h)).map (xRes hw_le)).map eLoc.toRingHom
  have hhit : Φ Pr = algebraMap A _ (sMon k hS g hg.1) * (Φ Ph) ^ K := by
    have h1 := congrArg (fun z => eLoc (xRes hw_le z)) hrV
    change eLoc (xRes hw_le (xRes _ (eb.symm _) * xRes _ (h ^ K))) =
      eLoc (xRes hw_le (xRes _ rV)) at h1
    simp only [map_mul, map_pow, xRes_comp, heLa, eb.apply_symm_apply] at h1
    have hFr : Φ Pr = eLoc (xRes hw_V rV) := by
      dsimp only [Φ, RingHom.comp_apply]; change eLoc (xRes hw_V (ι.app _ (ePoly Pr))) = _; rw [hPr]
    have hFh : Φ Ph = eLoc (xRes hw_V h) := by
      dsimp only [Φ, RingHom.comp_apply]; change eLoc (xRes hw_V (ι.app _ (ePoly Ph))) = _; rw [hPh]
    rw [hFr, hFh, ← h1]
  have hhit' : ∃ (P : MvPolynomial {l : Fin (N + 1) // l ≠ l₀} k)
      (u : Localization.Away (eb w)), IsUnit u ∧ Φ P = algebraMap _ _ (sMon k hS g hg.1) * u :=
    ⟨Pr, (Φ Ph) ^ K, hh_unit.pow K, hhit⟩
  rcases mgDet k hS hg hw_ne hw0n Φ hΦ_C
      (fun l : {l : Fin (N + 1) // l ≠ l₀} => eb (sb l.1)) hΦ_X hhit' with h0 | ⟨l, hl⟩
  · exact ⟨l₀, h0⟩
  · exact ⟨l.1, hl⟩
private theorem pbFac (k : Type u) [CommRing k] {N : ℕ}
    {X : Scheme.{u}} (ι : X ⟶ projectiveSpace k N) {α : Type u} (C : CocycleData X α)
    (eι : (Scheme.Modules.pullback ι).obj (serreTwistOne k N) ≅ C.sheaf) :
    ∃ u : ∀ (b : α) (m : Fin (N + 1)), Γ(X, C.U b ⊓ (ι ⁻¹ᵁ projChart k N m))ˣ,
      ∀ (l : Fin (N + 1)) (b : α) (m : Fin (N + 1)),
        let σl : SheafOfModules.unit X.ringCatSheaf ⟶ C.sheaf :=
          (pullbackUnitIso ι).inv ≫ (Scheme.Modules.pullback ι).map
            ((serreCocycle k N).mkGlobalSection
              (fun i => projRatioSec k N l i.down le_rfl)
              (fun i j => by
                refine (projRatioSec_res k N l i.down le_rfl inf_le_left).trans ?_
                refine ((projRatioSec_mul k N l j.down i.down inf_le_right
                  inf_le_left).symm.trans (mul_comm _ _)).trans ?_
                exact congrArg (_ * ·)
                  (projRatioSec_res k N l j.down le_rfl inf_le_right).symm)) ≫
            (Scheme.Modules.pullback ι).map (serreTwistOneIso k N).inv ≫ eι.hom
        xRes (inf_le_left : C.U b ⊓ (ι ⁻¹ᵁ projChart k N m) ≤ C.U b)
          (C.ofGlobalSection σl b) =
        (u b m).val *
          xRes inf_le_right (ι.app (projChart k N m) (projRatioSec k N l m le_rfl)) := by
  let D := (serreCocycle k N).pullback ι
  let eDC : D.sheaf ≅ C.sheaf := ((serreCocycle k N).pullbackIso ι).symm ≪≫
      (Scheme.Modules.pullback ι).mapIso (serreTwistOneIso k N).symm ≪≫ eι
  have heDC : eDC.hom = ((serreCocycle k N).pullbackIso ι).inv ≫
    (Scheme.Modules.pullback ι).map (serreTwistOneIso k N).inv ≫ eι.hom := rfl
  clear_value eDC
  let toU : ∀ (b : α) (m : Fin (N + 1)), Γ(X, C.U b ⊓ D.U ⟨m⟩) →ₗ[Γ(X, C.U b ⊓ D.U ⟨m⟩)]
      Γ(X, C.U b ⊓ D.U ⟨m⟩) := fun b m =>
    let W := C.U b ⊓ D.U ⟨m⟩
    let eC := C.trivLinearEquiv b (inf_le_left : W ≤ C.U b)
    let eD := D.trivLinearEquiv ⟨m⟩ (inf_le_right : W ≤ D.U ⟨m⟩)
    { toFun := fun r => eC (eDC.hom.val.app (op W) (eD.symm r))
      map_add' := fun r₁ r₂ => (congrArg eC (by
        rw [eD.symm.map_add]; exact (eDC.hom.val.app (op W)).hom.map_add _ _)).trans
          (eC.map_add _ _)
      map_smul' := fun c r => by
        rw [eD.symm.map_smul]
        exact (congrArg eC ((eDC.hom.val.app (op W)).hom.map_smul c (eD.symm r))).trans
          (eC.map_smul c _) }
  let invU : ∀ (b : α) (m : Fin (N + 1)), Γ(X, C.U b ⊓ D.U ⟨m⟩) →ₗ[Γ(X, C.U b ⊓ D.U ⟨m⟩)]
      Γ(X, C.U b ⊓ D.U ⟨m⟩) := fun b m =>
    let W := C.U b ⊓ D.U ⟨m⟩
    let eC := C.trivLinearEquiv b (inf_le_left : W ≤ C.U b)
    let eD := D.trivLinearEquiv ⟨m⟩ (inf_le_right : W ≤ D.U ⟨m⟩)
    { toFun := fun r => eD (eDC.inv.val.app (op W) (eC.symm r))
      map_add' := fun r₁ r₂ => (congrArg eD (by
        rw [eC.symm.map_add]; exact (eDC.inv.val.app (op W)).hom.map_add _ _)).trans
          (eD.map_add _ _)
      map_smul' := fun c r => by
        rw [eC.symm.map_smul]
        exact (congrArg eD ((eDC.inv.val.app (op W)).hom.map_smul c (eC.symm r))).trans
          (eD.map_smul c _) }
  let u : ∀ (b : α) (m : Fin (N + 1)), Γ(X, C.U b ⊓ D.U ⟨m⟩)ˣ := fun b m =>
    { val := toU b m 1
      inv := invU b m 1
      val_inv := by
        have h1 : toU b m (invU b m 1) = 1 := by
          dsimp only [toU, invU, LinearMap.coe_mk, AddHom.coe_mk]
          have : eDC.hom.val.app (op (C.U b ⊓ D.U ⟨m⟩))
              (eDC.inv.val.app (op (C.U b ⊓ D.U ⟨m⟩))
                ((C.trivLinearEquiv b inf_le_left).symm 1)) =
              (C.trivLinearEquiv b inf_le_left).symm 1 := by
            change ((eDC.inv ≫ eDC.hom).val.app _) _ = _; rw [eDC.inv_hom_id]; rfl
          exact (congrArg (C.trivLinearEquiv b inf_le_left)
            ((congrArg (eDC.hom.val.app (op (C.U b ⊓ D.U ⟨m⟩)))
              ((D.trivLinearEquiv ⟨m⟩ inf_le_right).symm_apply_apply _)).trans this)).trans
            ((C.trivLinearEquiv b inf_le_left).apply_symm_apply 1)
        have h2 : toU b m (invU b m 1) = invU b m 1 * toU b m 1 :=
          (congrArg (toU b m) (mul_one _).symm).trans ((toU b m).map_smul (invU b m 1) 1)
        rw [mul_comm, ← h2, h1]
      inv_val := by
        have h1 : invU b m (toU b m 1) = 1 := by
          dsimp only [toU, invU, LinearMap.coe_mk, AddHom.coe_mk]
          have : eDC.inv.val.app (op (C.U b ⊓ D.U ⟨m⟩))
              (eDC.hom.val.app (op (C.U b ⊓ D.U ⟨m⟩))
                ((D.trivLinearEquiv ⟨m⟩ inf_le_right).symm 1)) =
              (D.trivLinearEquiv ⟨m⟩ inf_le_right).symm 1 := by
            change ((eDC.hom ≫ eDC.inv).val.app _) _ = _; rw [eDC.hom_inv_id]; rfl
          exact (congrArg (D.trivLinearEquiv ⟨m⟩ inf_le_right)
            ((congrArg (eDC.inv.val.app (op (C.U b ⊓ D.U ⟨m⟩)))
              ((C.trivLinearEquiv b inf_le_left).symm_apply_apply _)).trans this)).trans
            ((D.trivLinearEquiv ⟨m⟩ inf_le_right).apply_symm_apply 1)
        have h2 : invU b m (toU b m 1) = toU b m 1 * invU b m 1 :=
          (congrArg (invU b m) (mul_one _).symm).trans ((invU b m).map_smul (toU b m 1) 1)
        rw [mul_comm, ← h2, h1] }
  refine ⟨u, fun l b m => ?_⟩
  let W : X.Opens := C.U b ⊓ D.U ⟨m⟩
  let τl := (serreCocycle k N).mkGlobalSection
    (fun i => projRatioSec k N l i.down le_rfl)
    (fun i j => by
      refine (projRatioSec_res k N l i.down le_rfl inf_le_left).trans ?_
      refine ((projRatioSec_mul k N l j.down i.down inf_le_right
        inf_le_left).symm.trans (mul_comm _ _)).trans ?_
      exact congrArg (_ * ·) (projRatioSec_res k N l j.down le_rfl inf_le_right).symm)
  let ρl : SheafOfModules.unit X.ringCatSheaf ⟶ D.sheaf :=
    (pullbackUnitIso ι).inv ≫ (Scheme.Modules.pullback ι).map τl ≫ ((serreCocycle k N).pullbackIso
      ι).hom
  let σl : SheafOfModules.unit X.ringCatSheaf ⟶ C.sheaf :=
    (pullbackUnitIso ι).inv ≫ (Scheme.Modules.pullback ι).map τl ≫
      (Scheme.Modules.pullback ι).map (serreTwistOneIso k N).inv ≫ eι.hom
  have hσ_eq : ρl ≫ eDC.hom = σl := (congrArg (ρl ≫ ·) heDC).trans
    ((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans (congrArg _
      (Iso.hom_inv_id_assoc ((serreCocycle k N).pullbackIso ι)
        ((Scheme.Modules.pullback ι).map (serreTwistOneIso k N).inv ≫ eι.hom))))))
  let rl : Γ(X, W) := xRes (inf_le_right : W ≤ D.U ⟨m⟩)
    (ι.app (projChart k N m) (projRatioSec k N l m le_rfl))
  let oneW : (SheafOfModules.unit X.ringCatSheaf).val.obj (op W) := (1 : Γ(X, W))
  let oneT : (SheafOfModules.unit X.ringCatSheaf).val.obj (op ⊤) := (1 : Γ(X, ⊤))
  have hρ_W : (ρl.val.app (op W) oneW : D.secSubgroup W) =
      (D.trivLinearEquiv ⟨m⟩ (inf_le_right : W ≤ D.U ⟨m⟩)).symm rl := by
    apply (D.trivLinearEquiv ⟨m⟩ (inf_le_right : W ≤ D.U ⟨m⟩)).injective
    rw [LinearEquiv.apply_symm_apply]
    have huc : (pullbackUnitIso ι).inv ≫ (Scheme.Modules.pullback ι).map τl ≫
        ((serreCocycle k N).pullbackIso ι).hom =
        D.mkGlobalSection (fun j => ι.app (projChart k N j.down)
          (projRatioSec k N l j.down le_rfl))
          (fun j₁ j₂ => by
            let V12 := projChart k N j₁.down ⊓ projChart k N j₂.down
            have hn1 : xRes (inf_le_left : D.U j₁ ⊓ D.U j₂ ≤ D.U j₁)
                (ι.app _ (projRatioSec k N l j₁.down le_rfl)) =
                ι.app V12 (xRes inf_le_left (projRatioSec k N l j₁.down le_rfl)) :=
              (ConcreteCategory.congr_hom
                (ι.naturality (homOfLE (inf_le_left : V12 ≤ projChart k N j₁.down)).op) _).symm
            have hn2 : xRes (inf_le_right : D.U j₁ ⊓ D.U j₂ ≤ D.U j₂)
                (ι.app _ (projRatioSec k N l j₂.down le_rfl)) =
                ι.app V12 (xRes inf_le_right (projRatioSec k N l j₂.down le_rfl)) :=
              (ConcreteCategory.congr_hom
                (ι.naturality (homOfLE (inf_le_right : V12 ≤ projChart k N j₂.down)).op) _).symm
            refine hn1.trans ((congrArg (ι.app V12) ((projRatioSec_res ..).trans
              (((projRatioSec_mul k N l j₂.down j₁.down inf_le_right inf_le_left).symm.trans
                (mul_comm _ _)).trans (congrArg (_ * ·) (projRatioSec_res ..).symm)))).trans
              (((ι.app V12).hom.map_mul _ _).trans (congrArg (_ * ·) hn2.symm)))) :=
      CocycleData.pullback_mkGlobalSection ι (serreCocycle k N)
        (fun i => projRatioSec k N l i.down le_rfl) _ _
    change xRes (le_inf le_rfl inf_le_right) ((ρl.val.app (op W) oneW : D.secSubgroup W).1 ⟨m⟩) = rl
    refine (congrArg (fun φ : SheafOfModules.unit X.ringCatSheaf ⟶ D.sheaf =>
      xRes (le_inf le_rfl inf_le_right) ((φ.val.app (op W) oneW : D.secSubgroup W).1 ⟨m⟩))
        huc).trans ?_
    change xRes (le_inf le_rfl inf_le_right)
      (xRes inf_le_left (1 : Γ(X, W)) * xRes (inf_le_inf_right (D.U ⟨m⟩) le_top)
        (xRes inf_le_right (ι.app (projChart k N m) (projRatioSec k N l m le_rfl)))) = rl
    rw [xRes_one, one_mul, xRes_comp]; exact xRes_comp _ _ _
  have hnat_σ :
      (C.sheaf.val.map (homOfLE (le_top : W ≤ ⊤)).op (σl.val.app (op ⊤) oneT) : C.secSubgroup W) =
      σl.val.app (op W) oneW :=
    ((PresheafOfModules.naturality_apply σl.val (homOfLE (le_top : W ≤ ⊤)).op oneT).symm).trans
      (congrArg (σl.val.app (op W)) (xRes_one (le_top : W ≤ ⊤)))
  have hlhs : xRes (inf_le_left : W ≤ C.U b) (C.ofGlobalSection σl b) =
      (C.trivLinearEquiv b (inf_le_left : W ≤ C.U b)) (σl.val.app (op W) oneW) := by
    rw [← hnat_σ]
    change xRes _ (xRes (le_inf le_top le_rfl) ((σl.val.app (op ⊤) oneT : C.secSubgroup ⊤).1 b)) =
      xRes (le_inf le_rfl inf_le_left) (xRes (inf_le_inf_right (C.U b) le_top)
        ((σl.val.app (op ⊤) oneT : C.secSubgroup ⊤).1 b))
    rw [xRes_comp, xRes_comp]
  have hσ_app : (σl.val.app (op W) oneW : C.secSubgroup W) =
      eDC.hom.val.app (op W) (ρl.val.app (op W) oneW) := by
    rw [← hσ_eq]; rfl
  have htoU : (C.trivLinearEquiv b (inf_le_left : W ≤ C.U b)) (σl.val.app (op W) oneW) =
      (u b m).val * rl := by
    rw [hσ_app, hρ_W]
    exact (congrArg (toU b m) (mul_one rl).symm).trans
      (((toU b m).map_smul rl 1).trans (mul_comm _ _))
  exact hlhs.trans htoU
private noncomputable def glue2 (U₀ U₁ W : Scheme.{u})
    (f₀ : W ⟶ U₀) (f₁ : W ⟶ U₁) [IsOpenImmersion f₀] [IsOpenImmersion f₁]
    (τ : W ⟶ W) (hτ : τ ≫ τ = 𝟙 W) : Scheme.GlueData.{u} :=
  let Uf : ULift.{u} Bool → Scheme.{u}
    | ⟨false⟩ => U₀
    | ⟨true⟩ => U₁
  let Vf : ULift.{u} Bool × ULift.{u} Bool → Scheme.{u}
    | (⟨false⟩, ⟨false⟩) => U₀
    | (⟨true⟩, ⟨true⟩) => U₁
    | (⟨false⟩, ⟨true⟩) => W
    | (⟨true⟩, ⟨false⟩) => W
  let ff : ∀ i j : ULift.{u} Bool, Vf (i, j) ⟶ Uf i
    | ⟨false⟩, ⟨false⟩ => 𝟙 U₀
    | ⟨true⟩, ⟨true⟩ => 𝟙 U₁
    | ⟨false⟩, ⟨true⟩ => f₀
    | ⟨true⟩, ⟨false⟩ => f₁
  have hopen : ∀ i j, IsOpenImmersion (ff i j)
    | ⟨false⟩, ⟨false⟩ => inferInstance
    | ⟨true⟩, ⟨true⟩ => inferInstance
    | ⟨false⟩, ⟨true⟩ => inferInstance
    | ⟨true⟩, ⟨false⟩ => inferInstance
  have hmono : ∀ i j, Mono (ff i j) := fun i j => by let _ := hopen i j; infer_instance
  have hid : ∀ i, IsIso (ff i i)
    | ⟨false⟩ => inferInstance
    | ⟨true⟩ => inferInstance
  let tf : ∀ i j : ULift.{u} Bool, Vf (i, j) ⟶ Vf (j, i)
    | ⟨false⟩, ⟨false⟩ => 𝟙 U₀
    | ⟨true⟩, ⟨true⟩ => 𝟙 U₁
    | ⟨false⟩, ⟨true⟩ => τ
    | ⟨true⟩, ⟨false⟩ => τ
  have htf_inv : ∀ i j, tf i j ≫ tf j i = 𝟙 (Vf (i, j))
    | ⟨false⟩, ⟨false⟩ => Category.id_comp _
    | ⟨true⟩, ⟨true⟩ => Category.id_comp _
    | ⟨false⟩, ⟨true⟩ => hτ
    | ⟨true⟩, ⟨false⟩ => hτ
  let t'f : ∀ i j k : ULift.{u} Bool, pullback (ff i j) (ff i k) ⟶ pullback (ff j k) (ff j i)
    | ⟨false⟩, ⟨false⟩, _ => (pullbackSymmetry _ _).hom
    | ⟨true⟩, ⟨true⟩, _ => (pullbackSymmetry _ _).hom
    | ⟨false⟩, ⟨true⟩, ⟨true⟩ => pullback.lift (pullback.fst _ _ ≫ τ ≫ f₁) (pullback.fst _ _ ≫ τ)
          (Category.comp_id _)
    | ⟨true⟩, ⟨false⟩, ⟨false⟩ => pullback.lift (pullback.fst _ _ ≫ τ ≫ f₀) (pullback.fst _ _ ≫ τ)
          (Category.comp_id _)
    | ⟨false⟩, ⟨true⟩, ⟨false⟩ => pullback.lift (pullback.fst _ _ ≫ τ) (pullback.fst _ _ ≫ τ) rfl
    | ⟨true⟩, ⟨false⟩, ⟨true⟩ => pullback.lift (pullback.fst _ _ ≫ τ) (pullback.fst _ _ ≫ τ) rfl
  have htfac : ∀ i j k, t'f i j k ≫ pullback.snd _ _ = pullback.fst _ _ ≫ tf i j := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩
    · exact (pullbackSymmetry_hom_comp_snd _ _).trans (Category.comp_id _).symm
    · exact (pullbackSymmetry_hom_comp_snd _ _).trans (Category.comp_id _).symm
    · exact pullback.lift_snd _ _ _
    · exact pullback.lift_snd _ _ _
    · exact pullback.lift_snd _ _ _
    · exact pullback.lift_snd _ _ _
    · exact (pullbackSymmetry_hom_comp_snd _ _).trans (Category.comp_id _).symm
    · exact (pullbackSymmetry_hom_comp_snd _ _).trans (Category.comp_id _).symm
  { J := ULift.{u} Bool
    U := Uf
    V := Vf
    f := ff
    f_mono := hmono
    f_hasPullback := fun _ _ _ => inferInstance
    f_id := hid
    f_open := hopen
    t := tf
    t_id := by rintro ⟨_ | _⟩ <;> rfl
    t' := t'f
    t_fac := htfac
    cocycle := by
      have hfst_eq : ∀ (i j : ULift.{u} Bool) {Z : Scheme.{u}}
          (g₁ g₂ : Z ⟶ pullback (ff i j) (ff i j)),
          g₁ ≫ pullback.snd _ _ = g₂ ≫ pullback.snd _ _ → g₁ = g₂ :=
        fun i j {_} g₁ g₂ h => by
          let _ := hmono i j
          refine pullback.hom_ext ?_ h
          rw [← cancel_mono (ff i j), Category.assoc, Category.assoc, pullback.condition,
            ← Category.assoc, h, Category.assoc]
      have hid_snd : ∀ (i j : ULift.{u} Bool) {Z : Scheme.{u}}
          (g₁ g₂ : Z ⟶ pullback (ff i j) (ff i i)),
          g₁ ≫ pullback.fst _ _ = g₂ ≫ pullback.fst _ _ → g₁ = g₂ := by
        rintro ⟨_ | _⟩ j Z g₁ g₂ h
        · refine pullback.hom_ext h ?_
          have hc : ∀ g : Z ⟶ pullback (ff ⟨false⟩ j) (ff ⟨false⟩ ⟨false⟩),
              g ≫ pullback.snd _ _ = g ≫ pullback.fst _ _ ≫ ff ⟨false⟩ j := fun g =>
            (Category.comp_id _).symm.trans ((Category.assoc _ _ _).trans (congrArg (g ≫ ·)
              (pullback.condition (f := ff ⟨false⟩ j) (g := ff ⟨false⟩ ⟨false⟩)).symm))
          rw [hc g₁, hc g₂, ← Category.assoc, h, Category.assoc]
        · refine pullback.hom_ext h ?_
          have hc : ∀ g : Z ⟶ pullback (ff ⟨true⟩ j) (ff ⟨true⟩ ⟨true⟩),
              g ≫ pullback.snd _ _ = g ≫ pullback.fst _ _ ≫ ff ⟨true⟩ j := fun g =>
            (Category.comp_id _).symm.trans ((Category.assoc _ _ _).trans (congrArg (g ≫ ·)
              (pullback.condition (f := ff ⟨true⟩ j) (g := ff ⟨true⟩ ⟨true⟩)).symm))
          rw [hc g₁, hc g₂, ← Category.assoc, h, Category.assoc]
      have hid_fst : ∀ (i j : ULift.{u} Bool) {Z : Scheme.{u}}
          (g₁ g₂ : Z ⟶ pullback (ff i i) (ff i j)),
          g₁ ≫ pullback.snd _ _ = g₂ ≫ pullback.snd _ _ → g₁ = g₂ := by
        rintro ⟨_ | _⟩ j Z g₁ g₂ h
        · refine pullback.hom_ext ?_ h
          have hc : ∀ g : Z ⟶ pullback (ff ⟨false⟩ ⟨false⟩) (ff ⟨false⟩ j),
              g ≫ pullback.fst _ _ = g ≫ pullback.snd _ _ ≫ ff ⟨false⟩ j := fun g =>
            (Category.comp_id _).symm.trans ((Category.assoc _ _ _).trans (congrArg (g ≫ ·)
              (pullback.condition (f := ff ⟨false⟩ ⟨false⟩) (g := ff ⟨false⟩ j))))
          rw [hc g₁, hc g₂, ← Category.assoc, h, Category.assoc]
        · refine pullback.hom_ext ?_ h
          have hc : ∀ g : Z ⟶ pullback (ff ⟨true⟩ ⟨true⟩) (ff ⟨true⟩ j),
              g ≫ pullback.fst _ _ = g ≫ pullback.snd _ _ ≫ ff ⟨true⟩ j := fun g =>
            (Category.comp_id _).symm.trans ((Category.assoc _ _ _).trans (congrArg (g ≫ ·)
              (pullback.condition (f := ff ⟨true⟩ ⟨true⟩) (g := ff ⟨true⟩ j))))
          rw [hc g₁, hc g₂, ← Category.assoc, h, Category.assoc]
      rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩
      · apply pullback.hom_ext <;> simp [t'f]
      · refine hid_fst ⟨false⟩ ⟨true⟩ _ _ (Eq.trans ?_ (Category.id_comp _).symm)
        refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).trans
            ((pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) hτ).trans (Category.comp_id _))))))).trans
          (pullbackSymmetry_hom_comp_fst _ _)
      · refine hid_snd ⟨false⟩ ⟨true⟩ _ _ (Eq.trans ?_ (Category.id_comp _).symm)
        refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
            (pullbackSymmetry_hom_comp_fst _ _))).trans
            (pullback.lift_snd _ _ _)))).trans
          ((pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) hτ).trans (Category.comp_id _))))
      · refine hfst_eq ⟨false⟩ ⟨true⟩ _ _ (Eq.trans ?_ (Category.id_comp _).symm)
        refine (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).trans
            (pullbackSymmetry_hom_comp_fst_assoc _ _ _)))).trans
          ((pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) hτ).trans (Category.comp_id _))))).trans ?_
        let _ := hmono ⟨false⟩ ⟨true⟩
        exact (cancel_mono f₀).mp pullback.condition
      · refine hfst_eq ⟨true⟩ ⟨false⟩ _ _ (Eq.trans ?_ (Category.id_comp _).symm)
        refine (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).trans
            (pullbackSymmetry_hom_comp_fst_assoc _ _ _)))).trans
          ((pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) hτ).trans (Category.comp_id _))))).trans ?_
        let _ := hmono ⟨true⟩ ⟨false⟩
        exact (cancel_mono f₁).mp pullback.condition
      · refine hid_snd ⟨true⟩ ⟨false⟩ _ _ (Eq.trans ?_ (Category.id_comp _).symm)
        refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
            (pullbackSymmetry_hom_comp_fst _ _))).trans
            (pullback.lift_snd _ _ _)))).trans
          ((pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) hτ).trans (Category.comp_id _))))
      · refine hid_fst ⟨true⟩ ⟨false⟩ _ _ (Eq.trans ?_ (Category.id_comp _).symm)
        refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).trans
            ((pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) hτ).trans (Category.comp_id _))))))).trans
          (pullbackSymmetry_hom_comp_fst _ _)
      · apply pullback.hom_ext <;> simp [t'f] }
private theorem oiApp {A : Type u} [CommRing A] {X : Scheme.{u}}
    (i : Spec (.of A) ⟶ X) {U : X.Opens} [IsIso (i.app U)] (htop : i ⁻¹ᵁ U = ⊤) (f : Γ(X, U)) :
    i.app U f = (Spec (.of A)).presheaf.map (homOfLE le_top).op
      ((Scheme.ΓSpecIso (.of A)).inv
        ((asIso (i.app U) ≪≫ specOpenEqTopIso A htop).commRingCatIsoToRingEquiv f)) := by
  apply (ConcreteCategory.bijective_of_isIso (specOpenEqTopIso A htop).hom).1
  symm
  let m₁ := (homOfLE (le_top : i ⁻¹ᵁ U ≤ ⊤)).op
  let m₂ := (eqToHom htop.symm).op
  refine (congrArg (Scheme.ΓSpecIso (.of A)).hom
    (ConcreteCategory.congr_hom ((Spec (.of A)).presheaf.map_comp m₁ m₂).symm _)).trans ?_
  rw [Subsingleton.elim (m₁ ≫ m₂) (𝟙 (op ⊤)), CategoryTheory.Functor.map_id,
    CommRingCat.id_apply, Iso.inv_hom_id_apply]
  rfl
private theorem oiToC {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) (i : Spec (.of A) ⟶ X) {U : X.Opens}
    [IsIso (i.app U)] (htop : i ⁻¹ᵁ U = ⊤)
    (hip : i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k A))) (r : k) :
    (asIso (i.app U) ≪≫ specOpenEqTopIso A htop).commRingCatIsoToRingEquiv
      (xRes le_top (p.appTop ((Scheme.ΓSpecIso (.of k)).inv r))) = algebraMap k A r := by
  have h1 : (Spec (.of A)).presheaf.map (eqToHom htop.symm).op
      (i.app U (xRes le_top (p.appTop ((Scheme.ΓSpecIso (.of k)).inv r)))) =
      (i ≫ p).appTop ((Scheme.ΓSpecIso (.of k)).inv r) := by
    have hnat := ConcreteCategory.congr_hom (i.naturality (homOfLE (le_top : U ≤ ⊤)).op)
      (p.appTop ((Scheme.ΓSpecIso (.of k)).inv r))
    refine (congrArg ((Spec (.of A)).presheaf.map (eqToHom htop.symm).op) hnat).trans ?_
    let m₁ := ((Opens.map i.base).map (homOfLE (le_top : U ≤ ⊤))).op
    let m₂ := (eqToHom htop.symm).op
    refine (ConcreteCategory.congr_hom ((Spec (.of A)).presheaf.map_comp m₁ m₂).symm _).trans ?_
    exact (congrArg (fun g => (Spec (.of A)).presheaf.map g _)
      (Subsingleton.elim (m₁ ≫ m₂) (𝟙 (op ⊤)))).trans
      (ConcreteCategory.congr_hom ((Spec (.of A)).presheaf.map_id _) _)
  change (Scheme.ΓSpecIso (.of A)).hom
    ((Spec (.of A)).presheaf.map (eqToHom htop.symm).op
      (i.app U (xRes le_top (p.appTop ((Scheme.ΓSpecIso (.of k)).inv r))))) = _
  rw [h1, hip, specMap_appTop_ΓSpecIso_inv, Iso.inv_hom_id_apply]
private theorem cSurj (k : Type u) [Field k] {S : Set ℕ} (hS : IsNumericalSemigroup S)
    {H : Set ℕ} (hHS : H ⊆ S) (hcl : nsClose H = S) {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    (Ca : CocycleData X (ULift.{u} Bool)) {N : ℕ} (s : Fin (N + 1) → ∀ b, Γ(X, Ca.U b))
    (hs : ∀ l b₁ b₂, xRes inf_le_left (s l b₁) = (Ca.g b₁ b₂).val * xRes inf_le_right (s l b₂))
    (b : ULift.{u} Bool) (eb : Γ(X, Ca.U b) ≃+* semigroupSubalg k S hS)
    (hCb : ∀ r : k, eb (xRes le_top (p.appTop ((Scheme.ΓSpecIso (.of k)).inv r))) =
      algebraMap k _ r)
    (l : Fin (N + 1)) (hW : cocycleSecOpen Ca (s l) = Ca.U b) (hsl1 : s l b = 1)
    (hgen : ∀ (g : ℕ) (hg : g ∈ H), g ≠ 0 → ∃ l' : Fin (N + 1), l' ≠ l ∧
      eb (s l' b) = sMon k hS g (hHS hg)) :
    Function.Surjective (cocycleChartRingHom k p Ca s hs l) := by
  let ψ := eb.toRingHom.comp ((xRes (le_of_eq hW.symm)).comp (cocycleChartRingHom k p Ca s hs l))
  have hψ : Function.Surjective ψ := saSpan k hS hHS hcl ψ
    (fun r => ⟨MvPolynomial.C r, by
      dsimp only [ψ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [cocycleChartRingHom_C, xRes_comp (le_of_eq hW.symm) le_top, hCb]⟩)
    (fun g hg => if hg0 : g = 0 then ⟨1, by subst hg0; rw [sMon0]; exact map_one ψ⟩
      else let ⟨l', hne, hl'⟩ := hgen g hg hg0; ⟨MvPolynomial.X ⟨l', hne⟩, by
        dsimp only [ψ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
        rw [cocycleChartRingHom_X]
        have hsp := congrArg (xRes (le_inf (le_of_eq hW.symm) le_rfl : Ca.U b ≤ _))
          (cocycleSecRatio_spec Ca (s l) (s l') (hs l) (hs l') b)
        have hu1 : (cocycleSecInvUnit Ca (s l) (hs l) b).inv = 1 := by
          have hv := (cocycleSecInvUnit Ca (s l) (hs l) b).val_inv
          rwa [show (cocycleSecInvUnit Ca (s l) (hs l) b).val =
            xRes inf_le_right (s l b) from rfl, hsl1, map_one, one_mul] at hv
        rw [hu1, mul_one, xRes_comp, xRes_comp, xRes_id] at hsp; rw [hsp, hl']⟩)
  intro y; obtain ⟨P, hP⟩ := hψ (eb (xRes (le_of_eq hW.symm) y))
  dsimp only [ψ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at hP
  exact ⟨P, by
    simpa only [xRes_comp, xRes_id] using (congrArg (xRes (le_of_eq hW)) (eb.injective hP))⟩
private theorem pcVA (k : Type u) [Field k] {S₁ S₂ : Set ℕ}
    (hS₁ : IsNumericalSemigroup S₁) (hS₂ : IsNumericalSemigroup S₂)
    {c₁ : ℕ} (hc₁ : ∀ s : ℕ, c₁ ≤ s → s ∈ S₁)
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) (U : ULift.{u} Bool → X.Opens)
    (hU0 : IsAffineOpen (U ⟨false⟩)) (hU1 : IsAffineOpen (U ⟨true⟩))
    (hUW : IsAffineOpen (U ⟨false⟩ ⊓ U ⟨true⟩))
    (e₀ : Γ(X, U ⟨false⟩) ≃+* semigroupSubalg k S₁ hS₁)
    (e₁ : Γ(X, U ⟨true⟩) ≃+* semigroupSubalg k S₂ hS₂)
    (eW : Γ(X, U ⟨false⟩ ⊓ U ⟨true⟩) ≃+* Localization.Away (Polynomial.X : Polynomial k))
    (hW₀ : ∀ s : Γ(X, U ⟨false⟩), eW (xRes inf_le_left s) = sToL k hS₁ (e₀ s))
    (hb₀ : ∀ (s : ℕ) (hs : s ∈ S₁), X.basicOpen (e₀.symm (sMon k hS₁ s hs)) =
        if s = 0 then U ⟨false⟩ else U ⟨false⟩ ⊓ U ⟨true⟩)
    (hb₁ : ∀ (s : ℕ) (hs : s ∈ S₂), X.basicOpen (e₁.symm (sMon k hS₂ s hs)) =
        if s = 0 then U ⟨true⟩ else U ⟨false⟩ ⊓ U ⟨true⟩)
    {P₀ P₁ : X} (hPm₀ : P₀ ∈ U ⟨false⟩) (hPm₁ : P₁ ∈ U ⟨true⟩)
    (hPb₀ : ∀ f : Γ(X, U ⟨false⟩), P₀ ∈ X.basicOpen f ↔ (e₀ f).1.coeff 0 ≠ 0)
    (hPb₁ : ∀ f : Γ(X, U ⟨true⟩), P₁ ∈ X.basicOpen f ↔ (e₁ f).1.coeff 0 ≠ 0)
    (hC_p₀ : ∀ r : k, e₀ (xRes le_top (p.appTop ((Scheme.ΓSpecIso (.of k)).inv r))) =
      algebraMap k (semigroupSubalg k S₁ hS₁) r)
    (hC_p₁ : ∀ r : k, e₁ (xRes le_top (p.appTop ((Scheme.ΓSpecIso (.of k)).inv r))) =
      algebraMap k (semigroupSubalg k S₂ hS₂) r)
    (d : ℕ) (Ca : CocycleData X (ULift.{u} Bool)) (hCaU : Ca.U = U)
    (hsI : ∀ s : ∀ b : ULift.{u} Bool, Γ(X, Ca.U b),
      (∀ b₁ b₂, xRes (inf_le_left : Ca.U b₁ ⊓ Ca.U b₂ ≤ Ca.U b₁) (s b₁) =
        (Ca.g b₁ b₂).val * xRes inf_le_right (s b₂)) ↔
      ((∀ j : ℕ, d < j → (e₀ (xRes (by rw [hCaU]) (s ⟨false⟩))).1.coeff j = 0) ∧
       (∀ l : ℕ, d < l → (e₁ (xRes (by rw [hCaU]) (s ⟨true⟩))).1.coeff l = 0) ∧
       (∀ j : ℕ, j ≤ d → (e₁ (xRes (by rw [hCaU]) (s ⟨true⟩))).1.coeff (d - j) =
         (e₀ (xRes (by rw [hCaU]) (s ⟨false⟩))).1.coeff j)))
    (hd : 0 < d) :
    IsVeryAmpleOver k p Ca.sheaf ↔ IsPinchVeryAmple S₁ S₂ d 1 := by
  subst hCaU
  let R := Localization.Away (Polynomial.X : Polynomial k)
  let mSec : ∀ j : ℕ, j ∈ pinchSlice S₁ S₂ d 1 → ∀ b : ULift.{u} Bool, Γ(X, Ca.U b) := fun j hj b =>
      match b with
      | ⟨false⟩ => e₀.symm (sMon k hS₁ j hj.2.1)
      | ⟨true⟩ => e₁.symm (sMon k hS₂ (d - j) (by simpa only [mul_one] using hj.2.2))
  have hmS : ∀ (j : ℕ) (hj : j ∈ pinchSlice S₁ S₂ d 1) (b₁ b₂ : ULift.{u} Bool),
      xRes (inf_le_left : Ca.U b₁ ⊓ Ca.U b₂ ≤ Ca.U b₁) (mSec j hj b₁) =
        (Ca.g b₁ b₂).val * xRes inf_le_right (mSec j hj b₂) := fun j hj => by
    have hjd : j ≤ d := by simpa only [mul_one] using hj.1
    refine (hsI (mSec j hj)).mpr ?_
    simp only [xRes_id, mSec, e₀.apply_symm_apply, e₁.apply_symm_apply, sMon,
      Polynomial.coeff_X_pow]
    refine ⟨fun t ht => if_neg (by omega), fun l hl => if_neg (by omega), fun t ht => ?_⟩
    by_cases htj : t = j
    · rw [if_pos htj, if_pos (by omega)]
    · rw [if_neg htj, if_neg (by omega)]
  constructor
  · rintro ⟨N, ι, hιp, _, ⟨eι⟩⟩
    obtain ⟨uFac, huFac⟩ := pbFac k ι Ca eι
    let σl : Fin (N + 1) → (SheafOfModules.unit X.ringCatSheaf ⟶ Ca.sheaf) := fun l =>
      (pullbackUnitIso ι).inv ≫
      (Scheme.Modules.pullback ι).map
        ((serreCocycle k N).mkGlobalSection
          (fun i => projRatioSec k N l i.down le_rfl)
          (fun i j => by
            refine (projRatioSec_res k N l i.down le_rfl inf_le_left).trans ?_
            refine ((projRatioSec_mul k N l j.down i.down inf_le_right
              inf_le_left).symm.trans (mul_comm _ _)).trans ?_
            exact congrArg (_ * ·)
              (projRatioSec_res k N l j.down le_rfl inf_le_right).symm)) ≫
      (Scheme.Modules.pullback ι).map (serreTwistOneIso k N).inv ≫ eι.hom
    let s : Fin (N + 1) → ∀ b : ULift.{u} Bool, Γ(X, Ca.U b) := fun l => Ca.ofGlobalSection (σl l)
    have hss0 : ∀ l, (∀ j, d < j → (e₀ (s l ⟨false⟩)).1.coeff j = 0) ∧
        (∀ t, d < t → (e₁ (s l ⟨true⟩)).1.coeff t = 0) ∧
        (∀ j, j ≤ d → (e₁ (s l ⟨true⟩)).1.coeff (d - j) = (e₀ (s l ⟨false⟩)).1.coeff j) :=
      fun l => by simpa only [xRes_id] using (hsI (s l)).mp (Ca.ofGlobalSection_cocycle (σl l))
    have hcs₀ : ∀ (l : Fin (N + 1)) (j : ℕ),
        (e₀ (s l ⟨false⟩)).1.coeff j ≠ 0 → j ∈ pinchSlice S₁ S₂ d 1 := fun l j hne => by
      have hjd : j ≤ d := Nat.le_of_not_lt fun hgt => hne ((hss0 l).1 j hgt)
      refine ⟨by simpa only [mul_one] using hjd, (e₀ (s l ⟨false⟩)).2 j hne, ?_⟩
      simpa only [mul_one] using (e₁ (s l ⟨true⟩)).2 (d - j) (by rw [(hss0 l).2.2 j hjd]; exact hne)
    have hcs₁ : ∀ (l : Fin (N + 1)) (t : ℕ), (e₁ (s l ⟨true⟩)).1.coeff t ≠ 0 →
          t ∈ (fun j => d * 1 - j) '' pinchSlice S₁ S₂ d 1 := fun l t hne => by
      have htd : t ≤ d := Nat.le_of_not_lt fun hgt => hne ((hss0 l).2.1 t hgt)
      have h0 : (e₀ (s l ⟨false⟩)).1.coeff (d - t) ≠ 0 := by
        have h := (hss0 l).2.2 (d - t) (Nat.sub_le d t)
        rw [show d - (d - t) = t by omega] at h; exact h ▸ hne
      exact ⟨d - t, hcs₀ l (d - t) h0, by dsimp only; rw [mul_one]; omega⟩
    have hss : ∀ (l₀ : Fin (N + 1)) (b : ULift.{u} Bool),
        xRes (inf_le_left : Ca.U b ⊓ (ι ⁻¹ᵁ projChart k N l₀) ≤ Ca.U b) (s l₀ b) =
          (uFac b l₀).val := fun l₀ b => by
      simpa only [projRatioSec_self, map_one, mul_one] using huFac l₀ b l₀
    have hrs : ∀ (l₀ l : Fin (N + 1)) (b : ULift.{u} Bool),
        xRes (inf_le_left : Ca.U b ⊓ (ι ⁻¹ᵁ projChart k N l₀) ≤ Ca.U b) (s l₀ b) *
          xRes inf_le_right (ι.app (projChart k N l₀) (projRatioSec k N l l₀ le_rfl)) =
        xRes inf_le_left (s l b) := fun l₀ l b => by
      rw [hss l₀ b]; exact (huFac l b l₀).symm
    have hmbs : ∀ (l₀ : Fin (N + 1)) (b : ULift.{u} Bool) (x : X),
        x ∈ Ca.U b → x ∈ ι ⁻¹ᵁ projChart k N l₀ → x ∈ X.basicOpen (s l₀ b) :=
      fun l₀ b x hxU hxl => by
        have hmem : x ∈ X.basicOpen
            (xRes (inf_le_left : Ca.U b ⊓ (ι ⁻¹ᵁ projChart k N l₀) ≤ Ca.U b) (s l₀ b)) := by
          rw [hss, basicOpen_eq_of_isUnit (uFac b l₀).isUnit]; exact ⟨hxU, hxl⟩
        exact ((X.basicOpen_res (s l₀ b) (homOfLE inf_le_left).op) ▸ hmem).2
    obtain ⟨l₀, hl₀_mem⟩ := Opens.mem_iSup.mp
      (show ι P₀ ∈ ⨆ l, projChart k N l from (iSup_projChart k N).symm ▸ trivial)
    have hw0n : (e₀ (s l₀ ⟨false⟩)).1.coeff 0 ≠ 0 := (hPb₀ _).mp (hmbs l₀ ⟨false⟩ P₀ hPm₀ hl₀_mem)
    have hd_S₂ : d * 1 ∈ S₂ := by
      simpa only [mul_one, Nat.sub_zero] using (hcs₀ l₀ 0 hw0n).2.2
    obtain ⟨l₁, hl₁_mem⟩ := Opens.mem_iSup.mp
      (show ι P₁ ∈ ⨆ l, projChart k N l from (iSup_projChart k N).symm ▸ trivial)
    have hw1n : (e₁ (s l₁ ⟨true⟩)).1.coeff 0 ≠ 0 := (hPb₁ _).mp (hmbs l₁ ⟨true⟩ P₁ hPm₁ hl₁_mem)
    have hd_S₁ : d * 1 ∈ S₁ := by
      obtain ⟨j, hj, hjeq⟩ := hcs₁ l₁ 0 hw1n
      dsimp only at hjeq
      exact (show j = d * 1 by have := hj.1; omega) ▸ hj.2.1
    refine ⟨hd_S₁, hd_S₂,
      (nsClose_eq_iff_nsMinGen_subset hS₁.1 hS₁.2.1 (fun j hj => hj.2.1)).mpr fun g hg => ?_,
      (nsClose_eq_iff_nsMinGen_subset hS₂.1 hS₂.2.1
        (by rintro _ ⟨j, hj, rfl⟩; exact hj.2.2)).mpr fun g hg => ?_⟩
    · obtain ⟨l, hl⟩ := mgCh k hS₁ p ι hιp
        hU0 e₀ hC_p₀ hPm₀ hPb₀ l₀ hl₀_mem
        (fun l => s l ⟨false⟩) (fun l => hrs l₀ l ⟨false⟩) hw0n hg
      exact hcs₀ l g hl
    · obtain ⟨l, hl⟩ := mgCh k hS₂ p ι hιp
        hU1 e₁ hC_p₁ hPm₁ hPb₁ l₁ hl₁_mem
        (fun l => s l ⟨true⟩) (fun l => hrs l₁ l ⟨true⟩) hw1n hg
      exact hcs₁ l g hl
  · rintro ⟨hd_S₁, hd_S₂, hcl₁, hcl₂⟩
    rw [mul_one] at hd_S₁ hd_S₂
    have hfsl : (pinchSlice S₁ S₂ d 1).Finite :=
      (Set.finite_le_nat d).subset fun _ hj => (mul_one d) ▸ hj.1
    let F : Finset ℕ := hfsl.toFinset
    have hmF : ∀ j, j ∈ F ↔ j ∈ pinchSlice S₁ S₂ d 1 := fun _ => hfsl.mem_toFinset
    have h0_F : 0 ∈ F := (hmF 0).mpr ⟨Nat.zero_le _, hS₁.1, by simpa using hd_S₂⟩
    have hd_F : d ∈ F := (hmF d).mpr ⟨by omega, hd_S₁, by simpa using hS₂.1⟩
    let N : ℕ := F.card - 1
    have hN : N + 1 = F.card := Nat.sub_add_cancel (Finset.card_pos.mpr ⟨0, h0_F⟩)
    let eF : Fin (N + 1) ≃ F := (finCongr hN).trans F.equivFin.symm
    let s : Fin (N + 1) → ∀ b : ULift.{u} Bool, Γ(X, Ca.U b) :=
      fun l => mSec (eF l).1 ((hmF _).mp (eF l).2)
    have hs : ∀ l b₁ b₂, xRes (inf_le_left : Ca.U b₁ ⊓ Ca.U b₂ ≤ Ca.U b₁) (s l b₁) =
        (Ca.g b₁ b₂).val * xRes inf_le_right (s l b₂) :=
      fun l => hmS (eF l).1 ((hmF _).mp (eF l).2)
    have hop : ∀ l : Fin (N + 1), cocycleSecOpen Ca (s l) = if (eF l).1 = 0 then Ca.U ⟨false⟩
          else if (eF l).1 = d then Ca.U ⟨true⟩
          else Ca.U ⟨false⟩ ⊓ Ca.U ⟨true⟩ := fun l => by
      let j := (eF l).1
      have hj : j ≤ d := by have := ((hmF j).mp (eF l).2).1; omega
      have hb0 : X.basicOpen (s l ⟨false⟩) =
          if j = 0 then Ca.U ⟨false⟩ else Ca.U ⟨false⟩ ⊓ Ca.U ⟨true⟩ := hb₀ j _
      have hb1 : X.basicOpen (s l ⟨true⟩) =
          if d - j = 0 then Ca.U ⟨true⟩ else Ca.U ⟨false⟩ ⊓ Ca.U ⟨true⟩ := hb₁ (d - j) _
      have hsup : cocycleSecOpen Ca (s l) = X.basicOpen (s l ⟨false⟩) ⊔ X.basicOpen (s l ⟨true⟩) :=
        le_antisymm (iSup_le (by rintro ⟨_ | _⟩; exacts [le_sup_left, le_sup_right]))
          (sup_le (le_iSup (fun b : ULift.{u} Bool => X.basicOpen (s l b)) ⟨false⟩)
            (le_iSup (fun b : ULift.{u} Bool => X.basicOpen (s l b)) ⟨true⟩))
      rw [hsup, hb0, hb1]
      change (if j = 0 then _ else _) ⊔ (if d - j = 0 then _ else _) =
        if j = 0 then _ else if j = d then _ else _
      by_cases hj0 : j = 0
      · rw [if_pos hj0, if_pos hj0, if_neg (Nat.sub_ne_zero_of_lt (by simpa only [hj0] using hd))]
        exact sup_eq_left.mpr inf_le_left
      · rw [if_neg hj0, if_neg hj0]
        by_cases hjd : j = d
        · rw [if_pos hjd, if_pos (show d - j = 0 by omega)]; exact sup_eq_right.mpr inf_le_right
        · rw [if_neg hjd, if_neg (show d - j ≠ 0 by omega), sup_idem]
    have hcv : ∀ b (x : X), x ∈ Ca.U b → ∃ l : Fin (N + 1), x ∈ X.basicOpen (s l b) := by
      rintro ⟨_ | _⟩ x hx
      · refine ⟨eF.symm ⟨0, h0_F⟩, ?_⟩
        dsimp only [s, mSec]; rw [hb₀, Equiv.apply_symm_apply, if_pos rfl]; exact hx
      · refine ⟨eF.symm ⟨d, hd_F⟩, ?_⟩
        dsimp only [s, mSec]; rw [hb₁, Equiv.apply_symm_apply, if_pos (Nat.sub_self d)]; exact hx
    refine isVeryAmpleOver_of_cocycleSections k p Ca s hs hcv (fun l => ?_) (fun l => ?_)
    · rw [hop l]
      by_cases h1 : (eF l).1 = 0
      · rw [if_pos h1]; exact hU0
      · rw [if_neg h1]
        by_cases h2 : (eF l).1 = d
        · rw [if_pos h2]; exact hU1
        · rw [if_neg h2]; exact hUW
    · let φ := cocycleChartRingHom k p Ca s hs l
      let W := cocycleSecOpen Ca (s l)
      let j := (eF l).1
      have hj_le : j ≤ d := by have := ((hmF j).mp (eF l).2).1; omega
      by_cases hj0 : j = 0
      · exact cSurj k hS₁ (fun t ht => ht.2.1) hcl₁ p Ca s hs ⟨false⟩ e₀ hC_p₀ l
          ((hop l).trans (if_pos hj0))
          (by dsimp only [s, mSec]; have : (eF l).1 = 0 := hj0
              simp_rw [this, sMon0, map_one])
          (fun g hg hg0 => ⟨eF.symm ⟨g, (hmF g).mpr hg⟩, fun h => hg0 (by
            simpa [j] using (congrArg (fun m => (eF m).1) h).trans hj0),
            by dsimp only [s, mSec]; simp⟩)
      · by_cases hjd : j = d
        · exact cSurj k hS₂ (by rintro _ ⟨t, ht, rfl⟩; exact ht.2.2) hcl₂ p Ca s hs ⟨true⟩
            e₁ hC_p₁ l ((hop l).trans (by rw [if_neg hj0, if_pos hjd]))
            (by dsimp only [s, mSec]; have : d - (eF l).1 = 0 := by change d - j = 0; omega
                simp_rw [this, sMon0, map_one])
            (fun g ⟨t, ht, htg⟩ hg0 => ⟨eF.symm ⟨t, (hmF t).mpr ht⟩, fun h => hg0 (by
              have htd : t = d := by simpa [j] using (congrArg (fun m => (eF m).1) h).trans hjd
              exact htg.symm.trans (by dsimp only; rw [htd, mul_one, Nat.sub_self])),
              by subst htg; dsimp only [s, mSec]; simp [mul_one]⟩)
        · have hW : W = Ca.U ⟨false⟩ ⊓ Ca.U ⟨true⟩ := (hop l).trans (by rw [if_neg hj0, if_neg hjd])
          let ψ : MvPolynomial {m : Fin (N + 1) // m ≠ l} k →+* R :=
            eW.toRingHom.comp ((xRes (le_of_eq hW.symm)).comp φ)
          have hψ_C : ∀ r : k, algebraMap k R r ∈ ψ.range := fun r => ⟨MvPolynomial.C r, by
              dsimp only [ψ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
              rw [cocycleChartRingHom_C, xRes_comp (le_of_eq hW.symm) (le_top : W ≤ ⊤),
                ← xRes_comp inf_le_left (le_top : Ca.U ⟨false⟩ ≤ ⊤), hW₀, hC_p₀]; rfl⟩
          have hψd : ∀ t ∈ F, ((lU k) ^ ((t : ℤ) - (j : ℤ))).val ∈ ψ.range := fun t htF => by
              by_cases htj : t = j
              · subst htj; rw [sub_self, zpow_zero]; exact ψ.range.one_mem
              · let l' : Fin (N + 1) := eF.symm ⟨t, htF⟩
                have hne : l' ≠ l := fun h => htj (by
                  have := congrArg (fun m => (eF m).1) h
                  simpa only [l', Equiv.apply_symm_apply, j] using this)
                refine ⟨MvPolynomial.X ⟨l', hne⟩, ?_⟩
                dsimp only [ψ, φ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
                rw [cocycleChartRingHom_X]
                let hle : Ca.U ⟨false⟩ ⊓ Ca.U ⟨true⟩ ≤ W ⊓ Ca.U ⟨false⟩ :=
                  le_inf (le_of_eq hW.symm) inf_le_left
                let u := cocycleSecInvUnit Ca (s l) (hs l) ⟨false⟩
                have hu0 : u.val = xRes inf_le_right (s l ⟨false⟩) := rfl
                have hmul : xRes (inf_le_left : Ca.U ⟨false⟩ ⊓ Ca.U ⟨true⟩ ≤ _) (s l ⟨false⟩) *
                    xRes (le_of_eq hW.symm) (cocycleSecRatio Ca (s l) (s l') (hs l) (hs l')) =
                    xRes inf_le_left (s l' ⟨false⟩) := by
                  have hsp : xRes inf_le_left (cocycleSecRatio Ca (s l) (s l') (hs l) (hs l')) =
                      u.inv * xRes inf_le_right (s l' ⟨false⟩) :=
                    (cocycleSecRatio_spec Ca (s l) (s l') (hs l) (hs l') ⟨false⟩).trans
                      (mul_comm _ _)
                  have h1 := (congrArg (xRes hle u.val * ·) (congrArg (xRes hle) hsp)).trans
                    (((xRes hle).map_mul u.val _).symm.trans (congrArg (xRes hle)
                      ((mul_assoc u.val u.inv _).symm.trans
                        ((congrArg (· * _) u.val_inv).trans (one_mul _)))))
                  rwa [hu0, xRes_comp, xRes_comp, xRes_comp] at h1
                have he := congrArg eW hmul
                rw [map_mul, hW₀, hW₀] at he
                have hs_l : sToL k hS₁ (e₀ (s l ⟨false⟩)) = ((lU k) ^ (j : ℤ)).val := by
                  dsimp only [s, mSec]; rw [e₀.apply_symm_apply]
                  change algebraMap (Polynomial k) R (Polynomial.X ^ j) = _
                  rw [zpow_natCast, map_pow]; rfl
                have hs_l' : sToL k hS₁ (e₀ (s l' ⟨false⟩)) = ((lU k) ^ (t : ℤ)).val := by
                  dsimp only [s, mSec, l']; rw [Equiv.apply_symm_apply, e₀.apply_symm_apply]
                  change algebraMap (Polynomial k) R (Polynomial.X ^ t) = _
                  rw [zpow_natCast, map_pow]; rfl
                rw [hs_l, hs_l'] at he; apply ((lU k) ^ (j : ℤ)).isUnit.mul_left_cancel
                rw [he, ← Units.val_mul, ← zpow_add, add_sub_cancel]
          let Mz : AddSubmonoid ℤ :=
            { carrier := {z : ℤ | ((lU k) ^ z).val ∈ ψ.range}
              zero_mem' := ψ.range.one_mem
              add_mem' := fun {a b} ha hb => by
                change ((lU k) ^ (a + b)).val ∈ ψ.range
                rw [zpow_add, Units.val_mul]; exact ψ.range.mul_mem ha hb }
          have hP_mem : ((d - j : ℕ) : ℤ) ∈ Mz := by
            have : ((d - j : ℕ) : ℤ) = (d : ℤ) - (j : ℤ) := by omega
            rw [this]; exact hψd d hd_F
          have hQ_mem : -((j : ℕ) : ℤ) ∈ Mz := by
            change ((lU k) ^ (-((j : ℕ) : ℤ))).val ∈ ψ.range
            simpa only [Nat.cast_zero, zero_sub] using hψd 0 h0_F
          have hFc : ∀ n : ℕ, n ∈ S₁ → ∃ m : ℕ, (n : ℤ) - (m : ℤ) * (j : ℤ) ∈ Mz := fun n hn => by
              have hcl : n ∈ AddSubmonoid.closure (pinchSlice S₁ S₂ d 1) := by
                rw [← hcl₁] at hn; exact hn
              refine AddSubmonoid.closure_induction
                (fun t ht => ⟨1, by
                  change ((lU k) ^ ((t : ℤ) - ((1 : ℕ) : ℤ) * (j : ℤ))).val ∈ ψ.range
                  simpa only [Nat.cast_one, one_mul] using hψd t ((hmF t).mpr ht)⟩)
                ⟨0, by simp [Mz.zero_mem]⟩
                (fun a b _ _ ⟨ma, hma⟩ ⟨mb, hmb⟩ => ⟨ma + mb, by
                  have : ((a + b : ℕ) : ℤ) - ((ma + mb : ℕ) : ℤ) * (j : ℤ) =
                    ((a : ℤ) - (ma : ℤ) * (j : ℤ)) + ((b : ℤ) - (mb : ℤ) * (j : ℤ)) := by
                    push_cast; ring
                  rw [this]; exact Mz.add_mem hma hmb⟩) hcl
          obtain ⟨m₁, hm₁⟩ := hFc (c₁ + 1) (hc₁ (c₁ + 1) (by omega))
          obtain ⟨m₂, hm₂⟩ := hFc c₁ (hc₁ c₁ le_rfl)
          have hu₁ : ((c₁ + 1 : ℕ) : ℤ) - ((m₁ + m₂ : ℕ) : ℤ) * (j : ℤ) ∈ Mz := by
            have : ((c₁ + 1 : ℕ) : ℤ) - ((m₁ + m₂ : ℕ) : ℤ) * (j : ℤ) =
                (((c₁ + 1 : ℕ) : ℤ) - (m₁ : ℤ) * (j : ℤ)) + m₂ • (-(j : ℤ)) := by
              simp only [nsmul_eq_mul]; push_cast; ring
            rw [this]; exact Mz.add_mem hm₁ (Mz.nsmul_mem hQ_mem m₂)
          have hu₂ : (c₁ : ℤ) - ((m₁ + m₂ : ℕ) : ℤ) * (j : ℤ) ∈ Mz := by
            have : (c₁ : ℤ) - ((m₁ + m₂ : ℕ) : ℤ) * (j : ℤ) =
                ((c₁ : ℤ) - (m₂ : ℤ) * (j : ℤ)) + m₁ • (-(j : ℤ)) := by
              simp only [nsmul_eq_mul]; push_cast; ring
            rw [this]; exact Mz.add_mem hm₂ (Mz.nsmul_mem hQ_mem m₁)
          obtain ⟨h1_Mz, hm1_Mz⟩ := intTop
            (show 1 ≤ d - j by omega) (show 1 ≤ j by omega) hP_mem hQ_mem hu₁ hu₂
            (by push_cast; ring)
          have hX_in : algebraMap (Polynomial k) R Polynomial.X ∈ ψ.range := by
            have h1' : ((lU k) ^ (1 : ℤ)).val ∈ ψ.range := h1_Mz
            rwa [zpow_one] at h1'
          have hXi : ((lU k)⁻¹).val ∈ ψ.range := by
            have hm1' : ((lU k) ^ (-1 : ℤ)).val ∈ ψ.range := hm1_Mz
            rwa [zpow_neg_one] at hm1'
          have hpi : ∀ Q : Polynomial k, algebraMap (Polynomial k) R Q ∈ ψ.range :=
            fun Q => Polynomial.induction_on' Q
              (fun P₁ P₂ h1 h2 => by rw [map_add]; exact ψ.range.add_mem h1 h2)
              (fun n r => by
                rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
                exact ψ.range.mul_mem (hψ_C r) (ψ.range.pow_mem hX_in n))
          intro y
          obtain ⟨⟨Q, ⟨_, r, rfl⟩⟩, hQ⟩ :=
            IsLocalization.surj (Submonoid.powers (Polynomial.X : Polynomial k))
              (eW (xRes (le_of_eq hW.symm) y))
          have hy_eq : eW (xRes (le_of_eq hW.symm) y) =
              algebraMap (Polynomial k) R Q * (((lU k)⁻¹).val) ^ r := by
            apply ((lU k) ^ r).isUnit.mul_right_cancel
            rw [Units.val_pow_eq_pow_val, mul_assoc, ← mul_pow, Units.inv_mul, one_pow,
              mul_one, ← hQ, map_pow]; rfl
          obtain ⟨P, hP⟩ := ψ.range.mul_mem (hpi Q) (ψ.range.pow_mem hXi r)
          rw [← hy_eq] at hP
          dsimp only [ψ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at hP
          exact ⟨P, by simpa only [xRes_comp, xRes_id] using
            (congrArg (xRes (le_of_eq hW)) (eW.injective hP))⟩

end S4b

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace in
/-- **Explicit two-chart pinched monomial curves and exact positivity-semigroup formulas.**
Over any field `k` and for any two numerical semigroups `S_1, S_2`, the proper integral `k`-scheme
`X = Spec k[S_1] union_{Spec k[T, T^(-1)]} Spec k[S_2]` glued via `T |-> T^(-1)` carries a
`k`-rational point
`sigma`, a nonempty affine open chart isomorphic to `Spec k[S_2]` (hence non-normal whenever
`S_2 .= N`), and an ample invertible sheaf family `L_a` (`a >= 1`, with `L_{a b} ~= L_a^{\otimes
b}`)
whose effective, finitely globally generated, and very ample semigroups are given by the exact
combinatorial formulas in terms of `pinchSlice S_1 S_2 a m` and `IsPinchVeryAmple S_1 S_2 a m`. -/
theorem exists_pinchedCurve_family (k : Type u) [Field k] (S₁ S₂ : Set ℕ)
    (hS₁ : IsNumericalSemigroup S₁) (hS₂ : IsNumericalSemigroup S₂) :
    ∃ (X : Scheme.{u}) (_ : IsIntegral X) (p : X ⟶ Spec (.of k)) (_ : IsProper p)
      (σ : Spec (.of k) ⟶ X) (U₂ : X.Opens) (L : ℕ → X.Modules), σ ≫ p = 𝟙 (Spec (.of k)) ∧
      IsAffineOpen U₂ ∧ (U₂ : Set X).Nonempty ∧
      Nonempty (Γ(X, U₂) ≃+* semigroupSubalg k S₂ hS₂) ∧
      (∀ a : ℕ, 0 < a → IsAmpleOver k p (L a)) ∧
      (∀ a b : ℕ, Nonempty (L (a * b) ≅ tensorPower (L a) b)) ∧
      (∀ a : ℕ, 0 < a → effectiveSemigroup (L a) =
          {0} ∪ {m : ℕ | 0 < m ∧ (pinchSlice S₁ S₂ a m).Nonempty}) ∧
      (∀ a : ℕ, 0 < a → globallyGeneratedSemigroup (L a) =
          {0} ∪ {m : ℕ | 0 < m ∧ a * m ∈ S₁ ∧ a * m ∈ S₂}) ∧
      (∀ a : ℕ, 0 < a → veryAmpleSemigroup k p (L a) =
          {0} ∪ {m : ℕ | 0 < m ∧ IsPinchVeryAmple S₁ S₂ a m}) := by
  obtain ⟨Cr₁, hCr₁⟩ := ns_exists_conductor hS₁.2.2
  obtain ⟨Cr₂, hCr₂⟩ := ns_exists_conductor hS₂.2.2
  let c₁ : ℕ := max Cr₁ 1
  let c₂ : ℕ := max Cr₂ 1
  have hc₁1 : 1 ≤ c₁ := le_max_right _ 1
  have hc₂1 : 1 ≤ c₂ := le_max_right _ 1
  have hc₁ : ∀ s : ℕ, c₁ ≤ s → s ∈ S₁ := fun s hs => hCr₁ s (le_trans (le_max_left _ 1) hs)
  have hc₂ : ∀ s : ℕ, c₂ ≤ s → s ∈ S₂ := fun s hs => hCr₂ s (le_trans (le_max_left _ 1) hs)
  let A₁ := semigroupSubalg k S₁ hS₁
  let A₂ := semigroupSubalg k S₂ hS₂
  let R := Localization.Away (Polynomial.X : Polynomial k)
  let f₀ : Spec (.of R) ⟶ Spec (.of A₁) := Spec.map (CommRingCat.ofHom (sToL k hS₁).toRingHom)
  let f₁ : Spec (.of R) ⟶ Spec (.of A₂) := Spec.map (CommRingCat.ofHom (sToL k hS₂).toRingHom)
  obtain ⟨hf₀, hfr₀⟩ := oiSToL k hS₁ c₁ hc₁1 hc₁
  obtain ⟨hf₁, hfr₁⟩ := oiSToL k hS₂ c₂ hc₂1 hc₂
  let _ : IsOpenImmersion f₀ := hf₀
  let _ : IsOpenImmersion f₁ := hf₁
  let τ : Spec (.of R) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (lInv k))
  have hτ : τ ≫ τ = 𝟙 (Spec (.of R)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, lInv_inv, CommRingCat.ofHom_id, Spec.map_id]
  let D := glue2 (Spec (.of A₁)) (Spec (.of A₂)) (Spec (.of R)) f₀ f₁ τ hτ
  let X : Scheme.{u} := D.glued
  let i₀ : Spec (.of A₁) ⟶ X := D.ι ⟨false⟩
  let i₁ : Spec (.of A₂) ⟶ X := D.ι ⟨true⟩
  let jW : Spec (.of R) ⟶ X := f₀ ≫ i₀
  have _ : IsOpenImmersion i₀ := D.ι_isOpenImmersion ⟨false⟩
  have _ : IsOpenImmersion i₁ := D.ι_isOpenImmersion ⟨true⟩
  have _ : IsOpenImmersion jW := IsOpenImmersion.comp f₀ i₀
  have hglue : τ ≫ f₁ ≫ i₁ = jW := D.glue_condition ⟨false⟩ ⟨true⟩
  let pCh : ∀ b : D.J, D.U b ⟶ Spec (.of k)
    | ⟨false⟩ => Spec.map (CommRingCat.ofHom (algebraMap k A₁))
    | ⟨true⟩ => Spec.map (CommRingCat.ofHom (algebraMap k A₂))
  let p : X ⟶ Spec (.of k) := Limits.Multicoequalizer.desc D.diagram (Spec (.of k)) pCh (by
      rintro ⟨⟨_ | _⟩, ⟨_ | _⟩⟩
      · change 𝟙 _ ≫ _ = (𝟙 _ ≫ 𝟙 _) ≫ _; simp only [Category.id_comp]; rfl
      · change f₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap k A₁)) =
          (τ ≫ f₁) ≫ Spec.map (CommRingCat.ofHom (algebraMap k A₂))
        rw [Category.assoc]; simp only [f₀, f₁, τ, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 2; ext r
        change algebraMap k R r = lInv k (algebraMap k R r); exact (lInv_C k r).symm
      · change f₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap k A₂)) =
          (τ ≫ f₀) ≫ Spec.map (CommRingCat.ofHom (algebraMap k A₁))
        rw [Category.assoc]; simp only [f₀, f₁, τ, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 2; ext r
        change algebraMap k R r = lInv k (algebraMap k R r); exact (lInv_C k r).symm
      · change 𝟙 _ ≫ _ = (𝟙 _ ≫ 𝟙 _) ≫ _; simp only [Category.id_comp]; rfl)
  have hi₀_p : i₀ ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k A₁)) :=
    Limits.Multicoequalizer.π_desc D.diagram (Spec (.of k)) pCh _ ⟨false⟩
  have hi₁_p : i₁ ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k A₂)) :=
    Limits.Multicoequalizer.π_desc D.diagram (Spec (.of k)) pCh _ ⟨true⟩
  let ev₀ : A₁ →+* k := sEv0 k hS₁; let ev₁ : A₂ →+* k := sEv0 k hS₂
  let σ : Spec (.of k) ⟶ X := Spec.map (CommRingCat.ofHom ev₀) ≫ i₀
  have hσ_p : σ ≫ p = 𝟙 (Spec (.of k)) := by
    dsimp only [σ]; rw [Category.assoc, hi₀_p, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have : ev₀.comp (algebraMap k A₁) = RingHom.id k := by
      ext r; exact Polynomial.coeff_C_zero
    rw [this, CommRingCat.ofHom_id, Spec.map_id]
  let U : ULift.{u} Bool → X.Opens
    | ⟨false⟩ => i₀.opensRange
    | ⟨true⟩ => i₁.opensRange
  have hUc : (⨆ b : ULift.{u} Bool, U b) = ⊤ := top_le_iff.mp fun x _ => by
    obtain ⟨⟨_ | _⟩, y, rfl⟩ := D.ι_jointly_surjective x
    · exact Opens.mem_iSup.mpr ⟨⟨false⟩, show D.ι ⟨false⟩ y ∈ i₀.opensRange from ⟨y, rfl⟩⟩
    · exact Opens.mem_iSup.mpr ⟨⟨true⟩, show D.ι ⟨true⟩ y ∈ i₁.opensRange from ⟨y, rfl⟩⟩
  have hUi : U ⟨false⟩ ⊓ U ⟨true⟩ = jW.opensRange := by
    refine Opens.ext (Set.ext fun x => ⟨?_, ?_⟩)
    · intro hx
      obtain ⟨⟨y₀, rfl⟩, ⟨y₁, hy₁⟩⟩ : x ∈ i₀.opensRange ∧ x ∈ i₁.opensRange := hx
      let eLim : D.V (⟨false⟩, ⟨true⟩) ≅ Limits.pullback i₀ i₁ :=
        (D.vPullbackConeIsLimit ⟨false⟩ ⟨true⟩).conePointUniqueUpToIso (Limits.limit.isLimit _)
      have he_fst : eLim.hom ≫ Limits.pullback.fst i₀ i₁ = f₀ :=
        (D.vPullbackConeIsLimit ⟨false⟩ ⟨true⟩).conePointUniqueUpToIso_hom_comp
          (Limits.limit.isLimit _) Limits.WalkingCospan.left
      have hmem : y₀ ∈ (Limits.pullback.fst i₀ i₁).opensRange := by
        rw [Scheme.Hom.opensRange_pullbackFst]; exact ⟨y₁, hy₁⟩
      obtain ⟨z, rfl⟩ := hmem
      refine ⟨eLim.inv z, ?_⟩
      have : f₀ (eLim.inv z) = Limits.pullback.fst i₀ i₁ z := by
        rw [← he_fst]; change ((eLim.inv ≫ eLim.hom) ≫ Limits.pullback.fst i₀ i₁) z = _
        rw [eLim.inv_hom_id, Category.id_comp]
      change i₀ (f₀ (eLim.inv z)) = i₀ (Limits.pullback.fst i₀ i₁ z); rw [this]
    · rintro ⟨w, rfl⟩
      refine ⟨⟨f₀ w, rfl⟩, ⟨f₁ (τ w), ?_⟩⟩
      change (τ ≫ f₁ ≫ i₁) w = jW w; rw [hglue]
  have _ : IsIso (i₀.app (U ⟨false⟩)) := i₀.isIso_app (U ⟨false⟩) le_rfl
  have _ : IsIso (i₁.app (U ⟨true⟩)) := i₁.isIso_app (U ⟨true⟩) le_rfl
  have _ : IsIso (jW.app (U ⟨false⟩ ⊓ U ⟨true⟩)) :=
    jW.isIso_app (U ⟨false⟩ ⊓ U ⟨true⟩) (le_of_eq hUi)
  have htop₀ : i₀ ⁻¹ᵁ U ⟨false⟩ = ⊤ :=
    top_le_iff.mp fun y _ => show i₀ y ∈ i₀.opensRange from ⟨y, rfl⟩
  have htop₁ : i₁ ⁻¹ᵁ U ⟨true⟩ = ⊤ :=
    top_le_iff.mp fun y _ => show i₁ y ∈ i₁.opensRange from ⟨y, rfl⟩
  have htopW : jW ⁻¹ᵁ (U ⟨false⟩ ⊓ U ⟨true⟩) = ⊤ := top_le_iff.mp fun y _ => hUi.symm ▸ ⟨y, rfl⟩
  let e₀ : Γ(X, U ⟨false⟩) ≃+* A₁ :=
    (asIso (i₀.app (U ⟨false⟩)) ≪≫ specOpenEqTopIso A₁ htop₀).commRingCatIsoToRingEquiv
  let e₁ : Γ(X, U ⟨true⟩) ≃+* A₂ :=
    (asIso (i₁.app (U ⟨true⟩)) ≪≫ specOpenEqTopIso A₂ htop₁).commRingCatIsoToRingEquiv
  let eW : Γ(X, U ⟨false⟩ ⊓ U ⟨true⟩) ≃+* R :=
    (asIso (jW.app (U ⟨false⟩ ⊓ U ⟨true⟩)) ≪≫ specOpenEqTopIso R htopW).commRingCatIsoToRingEquiv
  have hW₀ : ∀ s : Γ(X, U ⟨false⟩), eW (xRes inf_le_left s) = sToL k hS₁ (e₀ s) := fun s => by
    have h1 : (Spec (.of R)).presheaf.map (eqToHom htopW.symm).op
        (jW.app (U ⟨false⟩ ⊓ U ⟨true⟩) (xRes inf_le_left s)) =
        f₀.appTop ((Spec (.of A₁)).presheaf.map (eqToHom htop₀.symm).op (i₀.app (U ⟨false⟩) s)) :=
      by
        have hnat := ConcreteCategory.congr_hom
          (jW.naturality (homOfLE (inf_le_left : U ⟨false⟩ ⊓ U ⟨true⟩ ≤ U ⟨false⟩)).op) s
        have hfnat := ConcreteCategory.congr_hom (f₀.naturality (eqToHom htop₀.symm).op)
          (i₀.app (U ⟨false⟩) s)
        refine (congrArg _ hnat).trans (Eq.trans ?_ hfnat.symm)
        let m₁ := ((Opens.map jW.base).map
          (homOfLE (inf_le_left : U ⟨false⟩ ⊓ U ⟨true⟩ ≤ U ⟨false⟩))).op
        let m₂ := (eqToHom htopW.symm).op
        let m₃ := ((Opens.map f₀.base).map (eqToHom htop₀.symm)).op
        exact (ConcreteCategory.congr_hom ((Spec (.of R)).presheaf.map_comp m₁ m₂).symm _).trans
          (congrArg (fun g => (Spec (.of R)).presheaf.map g _)
            (Subsingleton.elim (m₁ ≫ m₂) m₃))
    refine (congrArg (Scheme.ΓSpecIso (.of R)).hom h1).trans ?_
    change (f₀.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom) _ = _; rw [Scheme.ΓSpecIso_naturality]; rfl
  have hW₁ : ∀ s : Γ(X, U ⟨true⟩), eW (xRes inf_le_right s) = lInv k (sToL k hS₂ (e₁ s)) :=
    fun s => by
      have h1 : (Spec (.of R)).presheaf.map (eqToHom htopW.symm).op
          (jW.app (U ⟨false⟩ ⊓ U ⟨true⟩) (xRes inf_le_right s)) =
          (τ ≫ f₁).appTop
            ((Spec (.of A₂)).presheaf.map (eqToHom htop₁.symm).op (i₁.app (U ⟨true⟩) s)) := by
        have hnat := ConcreteCategory.congr_hom
          (jW.naturality (homOfLE (inf_le_right : U ⟨false⟩ ⊓ U ⟨true⟩ ≤ U ⟨true⟩)).op) s
        have hfnat := ConcreteCategory.congr_hom ((τ ≫ f₁).naturality (eqToHom htop₁.symm).op)
          (i₁.app (U ⟨true⟩) s)
        refine (congrArg _ hnat).trans (Eq.trans ?_ hfnat.symm)
        rw [Scheme.Hom.congr_app hglue.symm (U ⟨true⟩)]
        let m₀ := (eqToHom (congrArg (· ⁻¹ᵁ U ⟨true⟩) hglue.symm)).op
        let m₁ := ((Opens.map jW.base).map
          (homOfLE (inf_le_right : U ⟨false⟩ ⊓ U ⟨true⟩ ≤ U ⟨true⟩))).op
        let m₂ := (eqToHom htopW.symm).op
        let m₃ := ((Opens.map (τ ≫ f₁).base).map (eqToHom htop₁.symm)).op
        refine (congrArg _ (ConcreteCategory.congr_hom
          ((Spec (.of R)).presheaf.map_comp m₀ m₁).symm _)).trans ?_
        exact (ConcreteCategory.congr_hom
          ((Spec (.of R)).presheaf.map_comp (m₀ ≫ m₁) m₂).symm _).trans
          (congrArg (fun g => (Spec (.of R)).presheaf.map g _)
            (Subsingleton.elim ((m₀ ≫ m₁) ≫ m₂) m₃))
      have h2 : τ ≫ f₁ = Spec.map (CommRingCat.ofHom
            ((lInv k).comp (sToL k hS₂).toRingHom)) := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      refine (congrArg (Scheme.ΓSpecIso (.of R)).hom h1).trans ?_
      rw [h2]; change ((Spec.map _).appTop ≫ (Scheme.ΓSpecIso (.of R)).hom) _ = _
      rw [Scheme.ΓSpecIso_naturality]; rfl
  have hb₀ : ∀ (s : ℕ) (hs : s ∈ S₁), X.basicOpen (e₀.symm (sMon k hS₁ s hs)) =
        if s = 0 then U ⟨false⟩ else U ⟨false⟩ ⊓ U ⟨true⟩ := fun s hs => by
    by_cases hs0 : s = 0
    · subst hs0; rw [if_pos rfl, sMon0, map_one]
      exact basicOpen_eq_of_isUnit isUnit_one
    · rw [if_neg hs0, hUi]
      have hpre : i₀ ⁻¹ᵁ X.basicOpen (e₀.symm (sMon k hS₁ s hs)) =
          PrimeSpectrum.basicOpen (sMon k hS₁ c₁ (hc₁ c₁ le_rfl)) := by
        rw [Scheme.preimage_basicOpen, oiApp i₀ htop₀,
          show (asIso (i₀.app _) ≪≫ specOpenEqTopIso A₁ htop₀).commRingCatIsoToRingEquiv
            (e₀.symm _) = sMon k hS₁ s hs from e₀.apply_symm_apply _,
          Scheme.basicOpen_res, htop₀, top_inf_eq, basicOpen_eq_of_affine]
        exact saBOp k hS₁ (Nat.pos_of_ne_zero hs0) hc₁1 hs (hc₁ c₁ le_rfl)
      have himg : i₀ ''ᵁ (i₀ ⁻¹ᵁ X.basicOpen (e₀.symm (sMon k hS₁ s hs))) =
          X.basicOpen (e₀.symm (sMon k hS₁ s hs)) :=
        (i₀.image_preimage_eq_opensRange_inf _).trans (inf_eq_right.mpr (X.basicOpen_le _))
      rw [← himg, hpre, ← hfr₀, ← Scheme.Hom.opensRange_comp]
  have hb₁ : ∀ (s : ℕ) (hs : s ∈ S₂), X.basicOpen (e₁.symm (sMon k hS₂ s hs)) =
        if s = 0 then U ⟨true⟩ else U ⟨false⟩ ⊓ U ⟨true⟩ := fun s hs => by
    by_cases hs0 : s = 0
    · subst hs0; rw [if_pos rfl, sMon0, map_one]
      exact basicOpen_eq_of_isUnit isUnit_one
    · rw [if_neg hs0, hUi]
      have hpre : i₁ ⁻¹ᵁ X.basicOpen (e₁.symm (sMon k hS₂ s hs)) =
          PrimeSpectrum.basicOpen (sMon k hS₂ c₂ (hc₂ c₂ le_rfl)) := by
        rw [Scheme.preimage_basicOpen, oiApp i₁ htop₁,
          show (asIso (i₁.app _) ≪≫ specOpenEqTopIso A₂ htop₁).commRingCatIsoToRingEquiv
            (e₁.symm _) = sMon k hS₂ s hs from e₁.apply_symm_apply _,
          Scheme.basicOpen_res, htop₁, top_inf_eq, basicOpen_eq_of_affine]
        exact saBOp k hS₂ (Nat.pos_of_ne_zero hs0) hc₂1 hs (hc₂ c₂ le_rfl)
      have himg : i₁ ''ᵁ (i₁ ⁻¹ᵁ X.basicOpen (e₁.symm (sMon k hS₂ s hs))) =
          X.basicOpen (e₁.symm (sMon k hS₂ s hs)) :=
        (i₁.image_preimage_eq_opensRange_inf _).trans (inf_eq_right.mpr (X.basicOpen_le _))
      have hτw : ∀ w, τ (τ w) = w := fun w => by change (τ ≫ τ) w = w; rw [hτ]; rfl
      have hgw : ∀ w, (f₁ ≫ i₁) (τ w) = jW w := fun w => by
        change (τ ≫ f₁ ≫ i₁) w = jW w; rw [hglue]
      have hrng : (f₁ ≫ i₁).opensRange = jW.opensRange := Opens.ext (Set.ext fun _ =>
        ⟨fun ⟨w, hw⟩ => ⟨τ w, (hgw (τ w)).symm.trans ((congrArg (f₁ ≫ i₁) (hτw w)).trans hw)⟩,
         fun ⟨w, hw⟩ => ⟨τ w, (hgw w).trans hw⟩⟩)
      rw [← himg, hpre, ← hfr₁, ← Scheme.Hom.opensRange_comp, hrng]
  have _ : IsDomain A₁ := inferInstance
  have _ : IsDomain A₂ := inferInstance
  have _ : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors R
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (Polynomial.X_ne_zero (R := k))))
  have hW_ne : ((U ⟨false⟩ ⊓ U ⟨true⟩ : X.Opens) : Set X).Nonempty := by
    rw [hUi]
    obtain ⟨pt⟩ := (PrimeSpectrum.instNonemptyOfNontrivial : Nonempty (Spec (.of R)))
    exact ⟨jW pt, pt, rfl⟩
  have _ : IsIntegral X := by
    let Rc : ULift.{u} Bool → Type u | ⟨false⟩ => A₁ | ⟨true⟩ => A₂
    let _ : ∀ b, CommRing (Rc b) := fun ⟨b⟩ => by cases b <;> dsimp [Rc] <;> infer_instance
    let _ : ∀ b, IsDomain (Rc b) := fun ⟨b⟩ => by cases b <;> dsimp [Rc] <;> infer_instance
    let fc : ∀ b, Spec (.of (Rc b)) ⟶ X | ⟨false⟩ => i₀ | ⟨true⟩ => i₁
    let _ : ∀ b, IsOpenImmersion (fc b) := fun ⟨b⟩ => by cases b <;> dsimp [fc] <;> assumption
    have hfc : ∀ b, (fc b).opensRange = U b := fun ⟨b⟩ => by cases b <;> rfl
    refine isIntegral_of_open_domain_cover Rc fc (by simpa only [hfc] using hUc) ?_
    rintro ⟨_ | _⟩ ⟨_ | _⟩ <;> simp only [hfc]
    · exact let ⟨z, h0, _⟩ := hW_ne; ⟨z, h0, h0⟩
    · exact hW_ne
    · exact let ⟨z, h0, h1⟩ := hW_ne; ⟨z, h1, h0⟩
    · exact let ⟨z, _, h1⟩ := hW_ne; ⟨z, h1, h1⟩
  let gU : ℕ → ∀ b₁ b₂ : ULift.{u} Bool, Γ(X, U b₁ ⊓ U b₂)ˣ := fun d b₁ b₂ =>
    match b₁, b₂ with
    | ⟨false⟩, ⟨false⟩ => 1
    | ⟨true⟩, ⟨true⟩ => 1
    | ⟨false⟩, ⟨true⟩ => Units.map eW.symm.toRingHom.toMonoidHom ((lU k) ^ (d : ℤ))
    | ⟨true⟩, ⟨false⟩ => Units.map (xRes (le_inf inf_le_right inf_le_left)).toMonoidHom
          (Units.map eW.symm.toRingHom.toMonoidHom ((lU k) ^ (-(d : ℤ))))
  let Ca : ℕ → CocycleData X (ULift.{u} Bool) := fun d =>
    { U := U
      cover := hUc
      g := gU d
      diag := by rintro ⟨_ | _⟩ <;> rfl
      cocycle := by
        have hpn : (eW.symm ((lU k ^ (d : ℤ)).val)) * (eW.symm ((lU k ^ (-(d : ℤ))).val)) = 1 := by
          rw [← map_mul, ← Units.val_mul, zpow_neg, mul_inv_cancel, Units.val_one, map_one]
        rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩
        · change xRes _ 1 * xRes _ 1 = xRes _ 1; simp
        · change xRes _ 1 * xRes _ _ = xRes _ _; rw [map_one, one_mul]
        · let hle : U ⟨false⟩ ⊓ U ⟨true⟩ ⊓ U ⟨false⟩ ≤ U ⟨false⟩ ⊓ U ⟨true⟩ := inf_le_left
          refine ((congrArg (_ * ·) (xRes_comp _ _ _)).trans
            ((xRes hle).map_mul _ _).symm).trans
              ((congrArg (xRes hle) hpn).trans ((xRes_one hle).trans (xRes_one _).symm))
        · change xRes _ _ * xRes _ 1 = xRes _ _; rw [map_one, mul_one]
        · change xRes _ (xRes _ _) * xRes _ 1 = xRes _ (xRes _ _)
          rw [map_one, mul_one, xRes_comp]
        · let hle : U ⟨true⟩ ⊓ U ⟨false⟩ ⊓ U ⟨true⟩ ≤ U ⟨false⟩ ⊓ U ⟨true⟩ :=
            le_inf (inf_le_left.trans inf_le_right) inf_le_right
          refine ((congrArg (· * _) (xRes_comp _ _ _)).trans
            ((xRes hle).map_mul _ _).symm).trans
              ((congrArg (xRes hle) ((mul_comm _ _).trans hpn)).trans
                ((xRes_one hle).trans (xRes_one _).symm))
        · change xRes _ 1 * xRes _ (xRes _ _) = xRes _ (xRes _ _)
          rw [map_one, one_mul, xRes_comp]
        · change xRes _ 1 * xRes _ 1 = xRes _ 1; simp }
  let L : ℕ → X.Modules := fun d => (Ca d).sheaf
  have ePow : ∀ d m : ℕ, L (d * m) ≅ tensorPower (L d) m := fun d m =>
    CocycleData.refineIso (Ca (d * m)) ((Ca d).pow m) id (fun _ => le_rfl)
      (by
        rintro ⟨_ | _⟩ ⟨_ | _⟩
        · exact ((congrArg (xRes _) (one_pow m)).trans (xRes_one _)).symm
        · refine Eq.trans ?_ (xRes_id _).symm
          change eW.symm ((lU k ^ ((d * m : ℕ) : ℤ)).val) = (eW.symm ((lU k ^ (d : ℤ)).val)) ^ m
          rw [← map_pow, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]; push_cast; rfl
        · refine Eq.trans ?_ (xRes_id _).symm
          change xRes _ (eW.symm ((lU k ^ (-((d * m : ℕ) : ℤ))).val)) =
            (xRes _ (eW.symm ((lU k ^ (-(d : ℤ))).val))) ^ m
          rw [← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
          exact congrArg (fun z : ℤ => xRes _ (eW.symm ((lU k ^ z).val)))
            (by push_cast; ring)
        · exact ((congrArg (xRes _) (one_pow m)).trans (xRes_one _)).symm) ≪≫
      ((Ca d).tensorPowerIso m).symm
  have hsI : ∀ (d : ℕ) (s : ∀ b : ULift.{u} Bool, Γ(X, U b)),
      (∀ b₁ b₂, xRes (inf_le_left : U b₁ ⊓ U b₂ ≤ U b₁) (s b₁) =
        ((Ca d).g b₁ b₂).val * xRes inf_le_right (s b₂)) ↔
      ((∀ j : ℕ, d < j → (e₀ (s ⟨false⟩)).1.coeff j = 0) ∧
       (∀ l : ℕ, d < l → (e₁ (s ⟨true⟩)).1.coeff l = 0) ∧
       (∀ j : ℕ, j ≤ d → (e₁ (s ⟨true⟩)).1.coeff (d - j) = (e₀ (s ⟨false⟩)).1.coeff j)) :=
    fun d s => by
      rw [← lPoly k d (e₀ (s ⟨false⟩)).1 (e₁ (s ⟨true⟩)).1]
      have h01 : (xRes (inf_le_left : U ⟨false⟩ ⊓ U ⟨true⟩ ≤ U ⟨false⟩) (s ⟨false⟩) =
          ((Ca d).g ⟨false⟩ ⟨true⟩).val * xRes inf_le_right (s ⟨true⟩)) ↔
          algebraMap (Polynomial k) R (e₀ (s ⟨false⟩)).1 = (lU k ^ (d : ℤ)).val *
              lInv k (algebraMap (Polynomial k) R (e₁ (s ⟨true⟩)).1) := by
        refine ⟨fun h => ?_, fun h => eW.injective ?_⟩
        · have he := congrArg eW h
          rw [map_mul, hW₀, hW₁] at he; change _ = eW (eW.symm _) * _ at he
          rwa [eW.apply_symm_apply] at he
        · rw [map_mul, hW₀, hW₁]
          change _ = eW (eW.symm _) * _; rw [eW.apply_symm_apply]; exact h
      refine ⟨fun h => h01.mp (h ⟨false⟩ ⟨true⟩), fun h => ?_⟩
      rintro ⟨_ | _⟩ ⟨_ | _⟩
      · change xRes _ _ = 1 * xRes _ _; rw [one_mul]
      · exact h01.mpr h
      · have h1 := h01.mpr h
        have h2 := congrArg (xRes (le_inf inf_le_right inf_le_left :
          U ⟨true⟩ ⊓ U ⟨false⟩ ≤ U ⟨false⟩ ⊓ U ⟨true⟩)) h1
        rw [map_mul, xRes_comp, xRes_comp] at h2
        let hswap : U ⟨true⟩ ⊓ U ⟨false⟩ ≤ U ⟨false⟩ ⊓ U ⟨true⟩ := le_inf inf_le_right inf_le_left
        have hnp : eW.symm ((lU k ^ (-(d : ℤ))).val) * eW.symm ((lU k ^ (d : ℤ)).val) = 1 := by
          rw [← map_mul, ← Units.val_mul, zpow_neg, inv_mul_cancel, Units.val_one, map_one]
        symm; refine ((congrArg (_ * ·) h2).trans (mul_assoc _ _ _).symm).trans ?_
        exact (congrArg (· * _) (((xRes hswap).map_mul _ _).symm.trans
          ((congrArg (xRes hswap) hnp).trans (xRes_one hswap)))).trans (one_mul _)
      · change xRes _ _ = 1 * xRes _ _; rw [one_mul]
  let mSec : ∀ (d j : ℕ), j ∈ pinchSlice S₁ S₂ d 1 → ∀ b : ULift.{u} Bool, Γ(X, U b) :=
    fun d j hj b =>
      match b with
      | ⟨false⟩ => e₀.symm (sMon k hS₁ j hj.2.1)
      | ⟨true⟩ => e₁.symm (sMon k hS₂ (d - j) (by simpa only [mul_one] using hj.2.2))
  have hmS : ∀ (d j : ℕ) (hj : j ∈ pinchSlice S₁ S₂ d 1) (b₁ b₂ : ULift.{u} Bool),
      xRes (inf_le_left : U b₁ ⊓ U b₂ ≤ U b₁) (mSec d j hj b₁) =
        ((Ca d).g b₁ b₂).val * xRes inf_le_right (mSec d j hj b₂) := fun d j hj => by
    have hjd : j ≤ d := by simpa only [mul_one] using hj.1
    refine (hsI d (mSec d j hj)).mpr ?_
    simp only [mSec, e₀.apply_symm_apply, e₁.apply_symm_apply, sMon, Polynomial.coeff_X_pow]
    refine ⟨fun t ht => if_neg (by omega), fun l hl => if_neg (by omega), fun t ht => ?_⟩
    by_cases htj : t = j
    · rw [if_pos htj, if_pos (by omega)]
    · rw [if_neg htj, if_neg (by omega)]
  have hslc : ∀ a m : ℕ, pinchSlice S₁ S₂ (a * m) 1 = pinchSlice S₁ S₂ a m := fun a m => by
    ext j; simp only [pinchSlice, mul_one]
  let P₀ : X := i₀ ⟨RingHom.ker ev₀, RingHom.ker_isPrime ev₀⟩
  let P₁ : X := i₁ ⟨RingHom.ker ev₁, RingHom.ker_isPrime ev₁⟩
  have hPm₀ : P₀ ∈ U ⟨false⟩ := ⟨_, rfl⟩
  have hPm₁ : P₁ ∈ U ⟨true⟩ := ⟨_, rfl⟩
  have hPb₀ : ∀ f : Γ(X, U ⟨false⟩), P₀ ∈ X.basicOpen f ↔ (e₀ f).1.coeff 0 ≠ 0 := fun f => by
    change (⟨RingHom.ker ev₀, _⟩ : Spec (.of A₁)) ∈ i₀ ⁻¹ᵁ X.basicOpen f ↔ _
    rw [Scheme.preimage_basicOpen, oiApp i₀ htop₀ f, Scheme.basicOpen_res, basicOpen_eq_of_affine]
    exact ⟨fun h => h.2, fun h => ⟨hPm₀, h⟩⟩
  have hPb₁ : ∀ f : Γ(X, U ⟨true⟩), P₁ ∈ X.basicOpen f ↔ (e₁ f).1.coeff 0 ≠ 0 := fun f => by
    change (⟨RingHom.ker ev₁, _⟩ : Spec (.of A₂)) ∈ i₁ ⁻¹ᵁ X.basicOpen f ↔ _
    rw [Scheme.preimage_basicOpen, oiApp i₁ htop₁ f, Scheme.basicOpen_res, basicOpen_eq_of_affine]
    exact ⟨fun h => h.2, fun h => ⟨hPm₁, h⟩⟩
  have hC_p₀ : ∀ r : k, e₀ (xRes le_top (p.appTop ((Scheme.ΓSpecIso (.of k)).inv r))) =
      algebraMap k A₁ r := oiToC p i₀ htop₀ hi₀_p
  have hC_p₁ : ∀ r : k, e₁ (xRes le_top (p.appTop ((Scheme.ΓSpecIso (.of k)).inv r))) =
      algebraMap k A₂ r := oiToC p i₁ htop₁ hi₁_p
  have hvaI : ∀ d : ℕ, 0 < d → (IsVeryAmpleOver k p (L d) ↔ IsPinchVeryAmple S₁ S₂ d 1) :=
    fun d hd => pcVA k hS₁ hS₂ hc₁ p U
      (isAffineOpen_opensRange i₀) (isAffineOpen_opensRange i₁)
      (hUi.symm ▸ isAffineOpen_opensRange jW) e₀ e₁ eW hW₀ hb₀ hb₁
      hPm₀ hPm₁ hPb₀ hPb₁ hC_p₀ hC_p₁ d (Ca d) rfl
      (fun s => by simpa only [xRes_id] using hsI d s) hd
  have hlva : ∀ a : ℕ, 0 < a → ∃ m : ℕ, 0 < m ∧ IsPinchVeryAmple S₁ S₂ a m := fun a ha => by
    let m : ℕ := 2 * (c₁ + c₂ + 1)
    have hm : 0 < m := by omega
    have ham : 2 * (c₁ + c₂ + 1) ≤ a * m := by
      simpa only [one_mul] using Nat.mul_le_mul_right m (show 1 ≤ a by omega)
    have hsub1 : ∀ g ∈ S₁, g ≤ c₁ + (c₁ + 1) → g ∈ pinchSlice S₁ S₂ a m := fun g hg hgle =>
      ⟨by omega, hg, hc₂ (a * m - g) (by omega)⟩
    have hsub2 : ∀ g ∈ S₂, g ≤ c₂ + (c₂ + 1) →
        g ∈ (fun j => a * m - j) '' pinchSlice S₁ S₂ a m := fun g hg hgle =>
      ⟨a * m - g, ⟨by omega, hc₁ (a * m - g) (by omega), by rwa [show a * m - (a * m - g) = g
        by omega]⟩, by dsimp only; omega⟩
    refine ⟨m, hm, hc₁ (a * m) (by omega), hc₂ (a * m) (by omega),
      (nsClose_eq_iff_nsMinGen_subset hS₁.1 hS₁.2.1 (fun j hj => hj.2.1)).mpr fun g hg => ?_,
      (nsClose_eq_iff_nsMinGen_subset hS₂.1 hS₂.2.1
        (by rintro _ ⟨j, hj, rfl⟩; exact hj.2.2)).mpr fun g hg => ?_⟩
    · refine hsub1 g hg.1 (by
        by_contra hgt
        exact hg.2.2 c₁ (hc₁ c₁ le_rfl) (g - c₁) (hc₁ (g - c₁) (by omega))
          (by omega) (by omega) (by omega))
    · refine hsub2 g hg.1 (by
        by_contra hgt
        exact hg.2.2 c₂ (hc₂ c₂ le_rfl) (g - c₂) (hc₂ (g - c₂) (by omega))
          (by omega) (by omega) (by omega))
  have hamp : ∀ a : ℕ, 0 < a → IsAmpleOver k p (L a) := fun a ha => by
    obtain ⟨m, hm, hpm⟩ := hlva a ha
    have hpm1 : IsPinchVeryAmple S₁ S₂ (a * m) 1 := by
      simpa only [IsPinchVeryAmple, hslc a m, mul_one] using hpm
    exact ⟨(Ca a).isInvertibleSheaf, m, hm,
      isVeryAmpleOver_of_iso (ePow a m) ((hvaI (a * m) (Nat.mul_pos ha hm)).mpr hpm1)⟩
  have _ : IsProper p := isProper_of_isAmpleOver k p (hamp 1 Nat.one_pos)
  refine ⟨X, inferInstance, p, inferInstance, σ, U ⟨true⟩, L, hσ_p,
    isAffineOpen_opensRange i₁, hW_ne.mono Set.inter_subset_right, ⟨e₁⟩,
    hamp, fun a b => ⟨ePow a b⟩, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · ext m
    simp only [effectiveSemigroup, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨hm, s, hs_ne⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨hm, ?_⟩
        let s' : (Ca (a * m)).secSubgroup ⊤ := (ePow a m).inv.val.app (op ⊤) s
        have hs'_ne : s' ≠ 0 := fun h0 => hs_ne (by
          have h := (congrArg ((ePow a m).hom.val.app (op ⊤)).hom h0).trans (LinearMap.map_zero _)
          change (((ePow a m).inv ≫ (ePow a m).hom).val.app (op ⊤)) s = 0 at h
          rwa [(ePow a m).inv_hom_id] at h)
        let f : ∀ b : ULift.{u} Bool, Γ(X, U b) := fun b => xRes (le_inf le_top le_rfl) (s'.1 b)
        have hf : ∀ b₁ b₂, xRes (inf_le_left : U b₁ ⊓ U b₂ ≤ U b₁) (f b₁) =
            ((Ca (a * m)).g b₁ b₂).val * xRes inf_le_right (f b₂) := fun b₁ b₂ => by
          simpa only [f, xRes_comp, xRes_id] using
            (Ca (a * m)).isSec_le s'.2 le_top inf_le_left inf_le_right
        have hspec := (hsI (a * m) f).mp hf
        have hf0_ne : e₀ (f ⟨false⟩) ≠ 0 := fun h0 => hs'_ne (Subtype.ext (funext (by
          rintro ⟨_ | _⟩
          · have : f ⟨false⟩ = 0 := e₀.injective (h0.trans (map_zero e₀).symm)
            change s'.1 ⟨false⟩ = 0
            simpa only [f, map_zero, xRes_comp, xRes_id] using
              (congrArg (xRes (inf_le_right : ⊤ ⊓ U ⟨false⟩ ≤ U ⟨false⟩)) this)
          · have h1 : e₁ (f ⟨true⟩) = 0 := Subtype.ext (Polynomial.ext fun t => by
              change (e₁ (f ⟨true⟩)).1.coeff t = (0 : Polynomial k).coeff t
              rw [Polynomial.coeff_zero]
              by_cases ht : a * m < t
              · exact hspec.2.1 t ht
              · have := hspec.2.2 (a * m - t) (Nat.sub_le _ _)
                rw [show a * m - (a * m - t) = t by omega, h0] at this
                exact this.trans (Polynomial.coeff_zero _))
            have : f ⟨true⟩ = 0 := e₁.injective (h1.trans (map_zero e₁).symm)
            change s'.1 ⟨true⟩ = 0
            simpa only [f, map_zero, xRes_comp, xRes_id] using
              (congrArg (xRes (inf_le_right : ⊤ ⊓ U ⟨true⟩ ≤ U ⟨true⟩)) this))))
        have hp_ne : (e₀ (f ⟨false⟩)).1 ≠ 0 := fun h => hf0_ne (Subtype.ext h)
        obtain ⟨j, hj⟩ := Polynomial.support_nonempty.mpr hp_ne
        have hj_ne : (e₀ (f ⟨false⟩)).1.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
        have hjd : j ≤ a * m := Nat.le_of_not_lt fun hgt => hj_ne (hspec.1 j hgt)
        exact ⟨j, hjd, (e₀ (f ⟨false⟩)).2 j hj_ne,
          (e₁ (f ⟨true⟩)).2 (a * m - j) (by rw [hspec.2.2 j hjd]; exact hj_ne)⟩
    · rintro (rfl | ⟨hm, j, hj⟩)
      · exact Or.inl rfl
      · have hj1 : j ∈ pinchSlice S₁ S₂ (a * m) 1 := (hslc a m).symm ▸ hj
        let σj := (Ca (a * m)).mkGlobalSection (mSec (a * m) j hj1) (hmS (a * m) j hj1)
        let oT : (SheafOfModules.unit X.ringCatSheaf).val.obj (op ⊤) := (1 : Γ(X, ⊤))
        refine Or.inr ⟨hm, (ePow a m).hom.val.app (op ⊤) (σj.val.app (op ⊤) oT), fun h0 => ?_⟩
        have hσ0 : σj.val.app (op ⊤) oT = 0 := by
          have h := (congrArg ((ePow a m).inv.val.app (op ⊤)).hom h0).trans (LinearMap.map_zero _)
          change (((ePow a m).hom ≫ (ePow a m).inv).val.app (op ⊤)) _ = 0 at h
          rwa [(ePow a m).hom_inv_id] at h
        have h1 : mSec (a * m) j hj1 ⟨false⟩ = 0 := ((xRes_id _).symm.trans
          ((xRes_comp (le_inf le_top le_rfl) inf_le_right _).symm.trans
            (congrArg (xRes (le_inf le_top le_rfl : U ⟨false⟩ ≤ ⊤ ⊓ U ⟨false⟩))
              (congrFun (congrArg Subtype.val
                (((unitHomEquivTop (Ca (a * m)).sheaf).apply_symm_apply _).symm.trans hσ0))
                ⟨false⟩)))).trans (map_zero _)
        have h2 := congrArg e₀ h1
        simp only [mSec, e₀.apply_symm_apply, map_zero] at h2
        exact pow_ne_zero j (Polynomial.X_ne_zero (R := k)) (congrArg Subtype.val h2)
  · ext m
    simp only [globallyGeneratedSemigroup, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨hm, hgg⟩)
      · exact Or.inl rfl
      · obtain ⟨k_s, s, hs, hcv⟩ := ((Ca (a * m)).isFinitelyGloballyGenerated_iff).mp
          (isFinitelyGloballyGenerated_of_iso (ePow a m).symm hgg)
        obtain ⟨l₀, hl₀⟩ := hcv ⟨false⟩ P₀ hPm₀
        obtain ⟨l₁, hl₁⟩ := hcv ⟨true⟩ P₁ hPm₁
        have hc0 : (e₀ (s l₀ ⟨false⟩)).1.coeff 0 ≠ 0 := (hPb₀ _).mp hl₀
        have hc1' : (e₁ (s l₁ ⟨true⟩)).1.coeff 0 ≠ 0 := (hPb₁ _).mp hl₁
        have hsp0 := (hsI (a * m) (s l₀)).mp (hs l₀)
        have hsp1 := (hsI (a * m) (s l₁)).mp (hs l₁)
        have ham2 : a * m ∈ S₂ := (e₁ (s l₀ ⟨true⟩)).2 (a * m) (by
            simpa only [Nat.sub_zero] using (hsp0.2.2 0 (Nat.zero_le _)).trans_ne hc0)
        have ham1 : a * m ∈ S₁ := (e₀ (s l₁ ⟨false⟩)).2 (a * m) (by
            have := hsp1.2.2 (a * m) le_rfl
            rw [Nat.sub_self] at this
            exact this.symm.trans_ne hc1')
        exact Or.inr ⟨hm, ham1, ham2⟩
    · rintro (rfl | ⟨hm, ham1, ham2⟩)
      · exact Or.inl rfl
      · have h0 : 0 ∈ pinchSlice S₁ S₂ (a * m) 1 := ⟨Nat.zero_le _, hS₁.1, by simpa using ham2⟩
        have hd : a * m ∈ pinchSlice S₁ S₂ (a * m) 1 := ⟨by simp, ham1, by simpa using hS₂.1⟩
        let s : Fin 2 → ∀ b : ULift.{u} Bool, Γ(X, U b) :=
          Fin.cases (mSec (a * m) 0 h0) (fun _ => mSec (a * m) (a * m) hd)
        refine Or.inr ⟨hm, isFinitelyGloballyGenerated_of_iso (ePow a m)
          (((Ca (a * m)).isFinitelyGloballyGenerated_iff).mpr ⟨2, s,
            Fin.cases (hmS (a * m) 0 h0) (fun _ => hmS (a * m) (a * m) hd), ?_⟩)⟩
        rintro ⟨_ | _⟩ x hx
        · exact ⟨0, by dsimp only [s]; rw [Fin.cases_zero, hb₀, if_pos rfl]; exact hx⟩
        · exact ⟨1, by
            change x ∈ X.basicOpen (mSec (a * m) (a * m) hd ⟨true⟩)
            rw [hb₁, if_pos (Nat.sub_self _)]; exact hx⟩
  · ext m
    simp only [veryAmpleSemigroup, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨hm, hv⟩)
      · exact Or.inl rfl
      · have h1 := (hvaI (a * m) (Nat.mul_pos ha hm)).mp
          (isVeryAmpleOver_of_iso (ePow a m).symm hv)
        exact Or.inr ⟨hm, by simpa only [IsPinchVeryAmple, hslc a m, mul_one] using h1⟩
    · rintro (rfl | ⟨hm, hpv⟩)
      · exact Or.inl rfl
      · have h1 : IsPinchVeryAmple S₁ S₂ (a * m) 1 := by
          simpa only [IsPinchVeryAmple, hslc a m, mul_one] using hpv
        exact Or.inr ⟨hm, isVeryAmpleOver_of_iso (ePow a m)
          ((hvaI (a * m) (Nat.mul_pos ha hm)).mpr h1)⟩

open AlgebraicGeometry CategoryTheory TopologicalSpace in
/-- **Simultaneous realization on explicit monomial-cusp rational curves.**
For every field `k` and every numerical semigroup `S`, there exist a numerical semigroup `S_2`, a
positive integer `a`, a proper integral `k`-scheme `X` (non-normal whenever `S .= N`) with a
`k`-rational section `sigma`, and a `p`-ample invertible sheaf `L` on `X` satisfying
`veryAmpleSemigroup k p L = S` and `globallyGeneratedSemigroup L = S` simultaneously. -/
theorem exists_pinchedCurve_simultaneous_realization (k : Type u) [Field k] (S : Set ℕ)
    (hS : IsNumericalSemigroup S) :
    ∃ (X : Scheme.{u}) (_ : IsIntegral X) (p : X ⟶ Spec (.of k)) (_ : IsProper p)
      (σ : Spec (.of k) ⟶ X) (L : X.Modules), σ ≫ p = 𝟙 (Spec (.of k)) ∧
      IsAmpleOver k p L ∧
      veryAmpleSemigroup k p L = S ∧
      globallyGeneratedSemigroup L = S ∧
      (S ≠ Set.univ → ∃ U : X.Opens, IsAffineOpen U ∧ (U : Set X).Nonempty ∧
        ¬ IsIntegrallyClosed Γ(X, U)) := by
  have huniv : IsNumericalSemigroup (Set.univ : Set ℕ) := ⟨trivial, fun _ _ _ _ => trivial, by simp⟩
  by_cases h1 : 1 ∈ S
  · have hSu : S = Set.univ := ns_eq_univ_of_one_mem hS.1 hS.2.1 h1
    subst hSu
    refine ⟨projectiveSpace k 1, isIntegral_projectiveSpace k 1,
      projectiveSpaceToSpec k 1, isProper_projectiveSpaceToSpec k 1,
      projectiveSpaceSection k 1, serreTwistOne k 1,
      projectiveSpaceSection_toSpec k 1, isAmpleOver_serreTwistOne k 1,
      veryAmpleSemigroup_projectiveSpace k 1, Set.eq_univ_of_univ_subset
        (veryAmpleSemigroup_projectiveSpace k 1 ▸
          veryAmpleSemigroup_subset_globallyGeneratedSemigroup k
            (projectiveSpaceToSpec k 1) (serreTwistOne k 1)),
      fun h => False.elim (h rfl)⟩
  · obtain ⟨G, a, ha, hS₂, hmem, hnotmem⟩ := aperyPinch_exists hS.1 hS.2.1 hS.2.2 h1
    let S₂ : Set ℕ := nsClose (G : Set ℕ)
    obtain ⟨X, hXint, p, hp, σ, U₂, L, hσp, hU₂_aff, hU₂_ne, ⟨eU₂⟩,
      hamp, _, _, hgg_eq, hva_eq⟩ := exists_pinchedCurve_family k Set.univ S₂ huniv hS₂
    have hmin_sub : nsMinGen S₂ ⊆ (G : Set ℕ) := fun g hg => by
      obtain ⟨v, hgv⟩ := nsClose_finset_decomp G hg.1
      have hgv' : g = ∑ x ∈ G.erase 0, v x * x := by
        by_cases h0G : 0 ∈ G
        · rw [hgv, ← Finset.add_sum_erase G (fun x => v x * x) h0G, mul_zero, zero_add]
        · rwa [Finset.erase_eq_of_notMem h0G]
      obtain ⟨x, hxG, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (show ∑ x ∈ G.erase 0, v x * x ≠ 0 from hgv' ▸ Nat.ne_of_gt hg.2.1)
      have hx_pos : 0 < x := Nat.pos_of_ne_zero (Finset.mem_erase.mp hxG).1
      have hvx : 1 ≤ v x := Nat.pos_of_ne_zero (left_ne_zero_of_mul hne)
      let rem : ℕ := (v x - 1) * x + ∑ y ∈ (G.erase 0).erase x, v y * y
      have hsplit : g = x + rem := by
        rw [hgv', ← Finset.add_sum_erase (G.erase 0) (fun y => v y * y) hxG]
        have hv1 : v x * x = x + (v x - 1) * x := by
          simpa only [add_mul, one_mul, add_comm] using
            congrArg (· * x) (Nat.sub_add_cancel hvx).symm
        rw [hv1, add_assoc]
      have hrem_S₂ : rem ∈ S₂ := hS₂.2.1 _ (ns_nsmul ⟨hS₂.1, hS₂.2.1⟩ (v x - 1)
          (nsClose_sub (Finset.mem_of_mem_erase hxG))) _
          (ns_sum ⟨hS₂.1, hS₂.2.1⟩ _ _ fun y hy => ns_nsmul ⟨hS₂.1, hS₂.2.1⟩ (v y)
            (nsClose_sub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))))
      have hrem0 : rem = 0 := by_contra fun h0 =>
        hg.2.2 x (nsClose_sub (Finset.mem_of_mem_erase hxG)) rem hrem_S₂
          hx_pos (Nat.pos_of_ne_zero h0) hsplit.symm
      rw [hrem0, add_zero] at hsplit; exact hsplit ▸ Finset.mem_of_mem_erase hxG
    have hva_S : veryAmpleSemigroup k p (L a) = S := by
      rw [hva_eq a ha]
      ext m
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [hS.1]
      · simp only [Nat.ne_of_gt hm, false_or, hm, true_and]
        rw [isPinchVeryAmple_univ_iff hS₂ ha hm]
        refine ⟨fun h => by_contra fun hnm => (hnotmem m hnm).1 h.1, fun hmS => ?_⟩
        obtain ⟨h1', h2', h3'⟩ := hmem m hm hmS
        exact ⟨h1', h2', fun g hg => h3' g (hmin_sub hg)⟩
    have hgg_S : globallyGeneratedSemigroup (L a) = S := by
      rw [hgg_eq a ha]
      ext m
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred, Set.mem_univ, true_and]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [hS.1]
      · simp only [Nat.ne_of_gt hm, false_or, hm, true_and]
        exact ⟨fun h => by_contra fun hnm => (hnotmem m hnm).1 h, fun hmS => (hmem m hm hmS).1⟩
    have hS₂_ne : S₂ ≠ Set.univ := fun hu => by
      have : a * 1 ∈ S₂ := hu ▸ trivial
      exact (hnotmem 1 h1).1 this
    exact ⟨X, hXint, p, hp, σ, L a, hσp, hamp a ha, hva_S, hgg_S,
      fun _ => ⟨U₂, hU₂_aff, hU₂_ne, fun hIC => by
        let _ := hIC
        exact not_isIntegrallyClosed_semigroupSubalg k hS₂ hS₂_ne
          (IsIntegrallyClosed.of_equiv eU₂)⟩⟩

open AlgebraicGeometry CategoryTheory in
/-- **Complete characterization of very ample semigroups (MathOverflow 512531).**
Over any field `k`, a subset `S subseteq N` is the semigroup `veryAmpleSemigroup k p L` of a
`p`-ample
invertible sheaf `L` on an integral proper `k`-scheme `p : X -> Spec k` if and only if `S` is a
numerical semigroup. -/
theorem realizable_veryAmpleSemigroup_iff (k : Type u) [Field k] (S : Set ℕ) :
    (∃ (X : Scheme.{u}) (_ : IsIntegral X) (p : X ⟶ Spec (.of k)) (_ : IsProper p)
      (L : X.Modules), IsAmpleOver k p L ∧ veryAmpleSemigroup k p L = S) ↔
    IsNumericalSemigroup S := by
  refine ⟨?_, fun hS => ?_⟩
  · rintro ⟨X, _, p, _, L, hL, rfl⟩
    exact isNumericalSemigroup_veryAmpleSemigroup k p hL
  · obtain ⟨X, hXi, p, hp, _, L, _, hL, hva, _, _⟩ :=
      exists_pinchedCurve_simultaneous_realization k S hS
    exact ⟨X, hXi, p, hp, L, hL, hva⟩

open AlgebraicGeometry CategoryTheory in
/-- **Simultaneous realization of very ample and finitely globally generated semigroups.**
Over any field `k`, a subset `S subseteq N` occurs simultaneously as `veryAmpleSemigroup k p L =
S` and
`globallyGeneratedSemigroup L = S` for an ample invertible sheaf `L` on an integral proper
`k`-scheme `X` if and only if `S` is a numerical semigroup. -/
theorem realizable_simultaneous_semigroup_iff (k : Type u) [Field k] (S : Set ℕ) :
    (∃ (X : Scheme.{u}) (_ : IsIntegral X) (p : X ⟶ Spec (.of k)) (_ : IsProper p)
      (L : X.Modules), IsAmpleOver k p L ∧ veryAmpleSemigroup k p L = S ∧
        globallyGeneratedSemigroup L = S) ↔
    IsNumericalSemigroup S := by
  refine ⟨?_, fun hS => ?_⟩
  · rintro ⟨X, _, p, _, L, hL, rfl, _⟩
    exact isNumericalSemigroup_veryAmpleSemigroup k p hL
  · obtain ⟨X, hXi, p, hp, _, L, _, hL, hva, hgg, _⟩ :=
      exists_pinchedCurve_simultaneous_realization k S hS
    exact ⟨X, hXi, p, hp, L, hL, hva, hgg⟩

open AlgebraicGeometry CategoryTheory in
/-- **Base-field and characteristic independence.**
For any two fields `k_1` and `k_2` (of arbitrary, possibly distinct characteristics and universes),
the class of subsets `S subseteq N` realizable as `veryAmpleSemigroup` of an ample invertible
sheaf on an
integral proper scheme over `k_1` coincides with the corresponding class over `k_2`. -/
theorem realizable_base_field_independent (k₁ : Type u) [Field k₁]
    (k₂ : Type v) [Field k₂] (S : Set ℕ) :
    (∃ (X : Scheme.{u}) (_ : IsIntegral X) (p : X ⟶ Spec (.of k₁)) (_ : IsProper p)
      (L : X.Modules), IsAmpleOver k₁ p L ∧ veryAmpleSemigroup k₁ p L = S) ↔
    (∃ (X : Scheme.{v}) (_ : IsIntegral X) (p : X ⟶ Spec (.of k₂)) (_ : IsProper p)
      (L : X.Modules), IsAmpleOver k₂ p L ∧ veryAmpleSemigroup k₂ p L = S) :=
  (realizable_veryAmpleSemigroup_iff k₁ S).trans (realizable_veryAmpleSemigroup_iff k₂ S).symm

open AlgebraicGeometry CategoryTheory in
/-- **Realization on products with projective spaces of every dimension.**
For every field `k`, every numerical semigroup `S`, and every `d : N`, there exists an integral
proper curve `C` over `k` with an ample invertible sheaf `L` such that `(C x_k P^d_k, L boxtimes
O(1))`
is an integral proper `k`-scheme with ample invertible sheaf realizing `S`. -/
theorem exists_realization_product_projectiveSpace (k : Type u) [Field k] (S : Set ℕ)
    (hS : IsNumericalSemigroup S) (d : ℕ) :
    ∃ (C : Scheme.{u}) (_ : IsIntegral C) (p : C ⟶ Spec (.of k)) (_ : IsProper p)
      (L : C.Modules),
      let fst := Limits.pullback.fst p (projectiveSpaceToSpec k d)
      let snd := Limits.pullback.snd p (projectiveSpaceToSpec k d)
      let Ld := tensorSheaf ((Scheme.Modules.pullback fst).obj L)
        ((Scheme.Modules.pullback snd).obj (serreTwistOne k d))
      IsIntegral (Limits.pullback p (projectiveSpaceToSpec k d)) ∧ IsProper (fst ≫ p) ∧
        IsAmpleOver k (fst ≫ p) Ld ∧
        veryAmpleSemigroup k (fst ≫ p) Ld = S := by
  obtain ⟨C, hCi, p, hp, σ, L, hσ, hL, hva, _, _⟩ :=
    exists_pinchedCurve_simultaneous_realization k S hS
  obtain ⟨hPi, hPp, hPa, hPs⟩ := veryAmpleSemigroup_product_projectiveSpace k p σ hσ hL d
  exact ⟨C, hCi, p, hp, L, hPi, hPp, hPa, hPs.trans hva⟩

open AlgebraicGeometry CategoryTheory in
/-- **Degree-one non-ordinary realization and three-way positivity separation on the cuspidal
quartic `X_k(N, <3, 4>)`.**
For every field `k`, on the single-cusp rational curve `X_k(N, <3, 4>)`, the degree-`1` ample
invertible sheaf `L_1` achieves the non-ordinary semigroup
`veryAmpleSemigroup k p L_1 = {0, 4} union {m | 7 <= m}`, strictly contained in
`globallyGeneratedSemigroup L_1 = <3, 4>`, strictly contained in `effectiveSemigroup L_1 = N`. -/
theorem cuspidalQuartic_degree_one_semigroups (k : Type u) [Field k] :
    ∃ (X : Scheme.{u}) (_ : IsIntegral X) (p : X ⟶ Spec (.of k)) (_ : IsProper p)
      (L₁ : X.Modules), IsAmpleOver k p L₁ ∧
      veryAmpleSemigroup k p L₁ = {0, 4} ∪ {m : ℕ | 7 ≤ m} ∧
      ¬ IsOrdinaryNumericalSemigroup (veryAmpleSemigroup k p L₁) ∧
      globallyGeneratedSemigroup L₁ = (AddSubmonoid.closure ({3, 4} : Set ℕ) : Set ℕ) ∧
      effectiveSemigroup L₁ = Set.univ := by
  have huniv : IsNumericalSemigroup (Set.univ : Set ℕ) := ⟨trivial, fun _ _ _ _ => trivial, by simp⟩
  obtain ⟨X, hXi, p, hp, _, _, L, _, _, _, _, hamp, _, heff, hgg, hva⟩ :=
    exists_pinchedCurve_family k Set.univ (nsClose ({3, 4} : Set ℕ))
      huniv isNumericalSemigroup_three_four
  have hva1 : veryAmpleSemigroup k p (L 1) = {0, 4} ∪ {m : ℕ | 7 ≤ m} := by
    rw [hva 1 Nat.one_pos, pinch_cuspidalQuartic_deg_one.1]
  refine ⟨X, hXi, p, hp, L 1, hamp 1 Nat.one_pos, hva1, ?_, ?_, ?_⟩
  · rw [hva1]
    rintro ⟨c, _, hc⟩
    have h4 : 4 ∈ ({0} : Set ℕ) ∪ {m : ℕ | c ≤ m} := hc ▸ Or.inl (Or.inr rfl)
    have hc4 : c ≤ 4 := h4.resolve_left (by norm_num)
    have h5 : 5 ∈ ({0, 4} : Set ℕ) ∪ {m : ℕ | 7 ≤ m} := hc.symm ▸ Or.inr (by change c ≤ 5; omega)
    rcases h5 with (h | h) | h <;> simp at h
  · rw [hgg 1 Nat.one_pos]
    change ({0} : Set ℕ) ∪ {m : ℕ | 0 < m ∧ 1 * m ∈ Set.univ ∧ 1 * m ∈ nsClose {3, 4}} =
      nsClose {3, 4}
    simpa only [one_mul, Set.mem_univ, true_and] using pinch_cuspidalQuartic_deg_one.2
  · rw [heff 1 Nat.one_pos]
    refine Set.eq_univ_of_forall fun m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Or.inl rfl
    · exact Or.inr ⟨hm, m, by omega, trivial, by
        simpa only [one_mul, Nat.sub_self] using isNumericalSemigroup_three_four.1⟩

open AlgebraicGeometry CategoryTheory in
/-- **Sharp minimal-degree realization of `<2, 5>` and strict three-way positivity separation.**
Over every field `k`, the degree-`2` ample invertible sheaf `L_2` on `X_k(N, <3, 4>)` satisfies
`veryAmpleSemigroup k p L_2 = <2, 5> ssubset globallyGeneratedSemigroup L_2 = {0} union {m | 2 <=
m} ssubset
effectiveSemigroup L_2 = N`, whereas degree `a = 1` never realizes `<2, 5>` on any pinched
monomial curve `X_k(S_1, S_2)`. -/
theorem cuspidalQuartic_positivity_separation (k : Type u) [Field k] :
    (∃ (X : Scheme.{u}) (_ : IsIntegral X) (p : X ⟶ Spec (.of k)) (_ : IsProper p)
      (L₂ : X.Modules), IsAmpleOver k p L₂ ∧
      veryAmpleSemigroup k p L₂ = (AddSubmonoid.closure ({2, 5} : Set ℕ) : Set ℕ) ∧
      globallyGeneratedSemigroup L₂ = {0} ∪ {m : ℕ | 2 ≤ m} ∧
      effectiveSemigroup L₂ = Set.univ) ∧
    (∀ S₁ S₂ : Set ℕ, IsNumericalSemigroup S₁ → IsNumericalSemigroup S₂ →
      {0} ∪ {m : ℕ | 0 < m ∧ IsPinchVeryAmple S₁ S₂ 1 m} ≠
        (AddSubmonoid.closure ({2, 5} : Set ℕ) : Set ℕ)) := by
  have huniv : IsNumericalSemigroup (Set.univ : Set ℕ) := ⟨trivial, fun _ _ _ _ => trivial, by simp⟩
  obtain ⟨X, hXi, p, hp, _, _, L, _, _, _, _, hamp, _, heff, hgg, hva⟩ :=
    exists_pinchedCurve_family k Set.univ (nsClose ({3, 4} : Set ℕ))
      huniv isNumericalSemigroup_three_four
  refine ⟨⟨X, hXi, p, hp, L 2, hamp 2 (by omega), ?_, ?_, ?_⟩,
    fun S₁ S₂ hS₁ _ => not_pinch_deg_one_two_five S₁ S₂ hS₁⟩
  · rw [hva 2 (by omega), pinch_cuspidalQuartic_deg_two.1]; rfl
  · rw [hgg 2 (by omega)]
    simpa only [Set.mem_univ, true_and] using pinch_cuspidalQuartic_deg_two.2
  · rw [heff 2 (by omega)]
    refine Set.eq_univ_of_forall fun m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Or.inl rfl
    · exact Or.inr ⟨hm, 2 * m, le_rfl, trivial, by
        simpa only [Nat.sub_self] using isNumericalSemigroup_three_four.1⟩

open AlgebraicGeometry CategoryTheory in
/-- **Sharp minimal-degree simultaneous realization of `<2, 5>`.**
Over every field `k`, the degree-`5` ample invertible sheaf `L_5` on `X_k(N, <4, 9, 10>)` achieves
`veryAmpleSemigroup k p L_5 = globallyGeneratedSemigroup L_5 = <2, 5>`, whereas no single-cusp
curve `X_k(N, S_2)` and no degree `1 <= a <= 4` achieves simultaneous realization of `<2, 5>`. -/
theorem minimal_simultaneous_two_five (k : Type u) [Field k] :
    (∃ (X : Scheme.{u}) (_ : IsIntegral X) (p : X ⟶ Spec (.of k)) (_ : IsProper p)
      (L₅ : X.Modules), IsAmpleOver k p L₅ ∧
      veryAmpleSemigroup k p L₅ = (AddSubmonoid.closure ({2, 5} : Set ℕ) : Set ℕ) ∧
      globallyGeneratedSemigroup L₅ = (AddSubmonoid.closure ({2, 5} : Set ℕ) : Set ℕ)) ∧
    (∀ (S₂ : Set ℕ) (a : ℕ), IsNumericalSemigroup S₂ → 1 ≤ a → a ≤ 4 →
      ¬ ({0} ∪ {m : ℕ | 0 < m ∧ IsPinchVeryAmple Set.univ S₂ a m} =
            (AddSubmonoid.closure ({2, 5} : Set ℕ) : Set ℕ) ∧
          {0} ∪ {m : ℕ | 0 < m ∧ a * m ∈ S₂} =
            (AddSubmonoid.closure ({2, 5} : Set ℕ) : Set ℕ))) := by
  have huniv : IsNumericalSemigroup (Set.univ : Set ℕ) := ⟨trivial, fun _ _ _ _ => trivial, by simp⟩
  obtain ⟨X, hXi, p, hp, _, _, L, _, _, _, _, hamp, _, _, hgg, hva⟩ :=
    exists_pinchedCurve_family k Set.univ (nsClose ({4, 9, 10} : Set ℕ))
      huniv isNumericalSemigroup_four_nine_ten
  refine ⟨⟨X, hXi, p, hp, L 5, hamp 5 (by omega), ?_, ?_⟩,
    fun S₂ a hS₂ ha1 ha4 => not_pinch_simultaneous_two_five_le_four S₂ hS₂ ha1 ha4⟩
  · rw [hva 5 (by omega), pinch_simultaneous_two_five_deg_five.1]; rfl
  · rw [hgg 5 (by omega)]
    exact (by simp only [Set.mem_univ, true_and] : _ = {0} ∪ {m | 0 < m ∧ 5 * m ∈ _}).trans
      pinch_simultaneous_two_five_deg_five.2

/-! ## Section 5: Normal Projective Toric Dichotomy via Lattice Polytopes -/

/-- A nonempty lattice polytope in `Z^d`, represented by a finite nonempty set of integer points
whose rational convex hull is `P`. -/
structure LatticePolytope (d : ℕ) where
  /-- Generating finite set of lattice points in `Z^d` (containing all vertices of `P`). -/
  pts : Finset (Fin d → ℤ)
  /-- Nonemptiness of the lattice polytope. -/
  nonempty : pts.Nonempty

/-- Membership of a rational vector `x` in `Q^d` in the rational convex hull of `P`. -/
def LatticePolytope.memQ {d : ℕ} (P : LatticePolytope d) (x : Fin d → ℚ) : Prop :=
  ∃ w : (Fin d → ℤ) → ℚ, (∀ v ∈ P.pts, 0 ≤ w v) ∧ (∑ v ∈ P.pts, w v) = 1 ∧
    ∀ i : Fin d, x i = ∑ v ∈ P.pts, w v * (v i : ℚ)

/-- Membership of a lattice vector `y` in `Z^d` in the rational dilation `m * P` (`m : N`). -/
def LatticePolytope.memDilate {d : ℕ} (P : LatticePolytope d) (m : ℕ) (y : Fin d → ℤ) : Prop :=
  ∃ w : (Fin d → ℤ) → ℚ, (∀ v ∈ P.pts, 0 ≤ w v) ∧ (∑ v ∈ P.pts, w v) = (m : ℚ) ∧
    ∀ i : Fin d, (y i : ℚ) = ∑ v ∈ P.pts, w v * (v i : ℚ)

/-- Membership of a lattice vector `y` in the tangent cone `cone(P - v)` intersected with `Z^d`. -/
def LatticePolytope.memCone {d : ℕ} (P : LatticePolytope d) (v y : Fin d → ℤ) : Prop :=
  ∃ w : (Fin d → ℤ) → ℚ, (∀ u ∈ P.pts, 0 ≤ w u) ∧
    ∀ i : Fin d, (y i : ℚ) = ∑ u ∈ P.pts, w u * ((u i - v i : ℤ) : ℚ)

/-- A lattice point `v` in `P.pts` is a vertex of `P` if some rational linear functional attains
its strict unique minimum on `P.pts` at `v`. -/
def LatticePolytope.IsVertex {d : ℕ} (P : LatticePolytope d) (v : Fin d → ℤ) : Prop :=
  v ∈ P.pts ∧ ∃ l : Fin d → ℚ, ∀ u ∈ P.pts, u ≠ v →
    (∑ i : Fin d, l i * (v i : ℚ)) < ∑ i : Fin d, l i * (u i : ℚ)

/-- A lattice polytope `P` in `Z^d` is full-dimensional if the differences `u - v` (`u, v` in
`P.pts`) span `Q^d`. -/
def LatticePolytope.IsFullDim {d : ℕ} (P : LatticePolytope d) : Prop :=
  ∃ v ∈ P.pts, Submodule.span ℚ
    {x : Fin d → ℚ | ∃ u ∈ P.pts, x = fun i => ((u i - v i : ℤ) : ℚ)} = ⊤

/-- The `m`-th positive dilate `m * P` satisfies the toric very-ampleness criterion if at every
vertex `v` of `P`, the shifted lattice points in `m * P - m * v` generate the saturated
tangent-cone monoid `cone(P - v)` intersected with `Z^d`. -/
def LatticePolytope.IsVeryAmpleDilate {d : ℕ} (P : LatticePolytope d) (m : ℕ) : Prop :=
  ∀ v : Fin d → ℤ, P.IsVertex v → ∀ y : Fin d → ℤ, P.memCone v y →
    y ∈ AddSubmonoid.closure {z : Fin d → ℤ | P.memDilate m (z + m • v)}

/-- A lattice polytope `P` in `Z^d` is smooth (Delzant) if at every vertex `v`, the saturated
tangent-cone monoid `cone(P - v)` intersected with `Z^d` admits a basis in `P - v`. -/
def LatticePolytope.IsSmooth {d : ℕ} (P : LatticePolytope d) : Prop :=
  ∀ v : Fin d → ℤ, P.IsVertex v → ∃ B : Fin d → (Fin d → ℤ),
      (∀ j : Fin d, P.memDilate 1 (B j + v)) ∧
      ∀ y : Fin d → ℤ, P.memCone v y → ∃ c : Fin d → ℕ, y = ∑ j : Fin d, c j • B j

/-- The numerical semigroup `{0} union {m >= 1 | m * P is very ample}` of very ample multiples of
the ample toric line bundle associated to a lattice polytope `P`. -/
def polytopeVeryAmpleSemigroup {d : ℕ} (P : LatticePolytope d) : Set ℕ :=
  {0} ∪ {m : ℕ | 0 < m ∧ P.IsVeryAmpleDilate m}
private theorem memDilate_shift_iff {d : ℕ} (P : LatticePolytope d) {v : Fin d → ℤ}
    (hv : v ∈ P.pts) (m : ℕ) (z : Fin d → ℤ) :
    P.memDilate m (z + m • v) ↔ ∃ w : (Fin d → ℤ) → ℚ, (∀ u ∈ P.pts, 0 ≤ w u) ∧
      (∑ u ∈ P.pts, w u) ≤ (m : ℚ) ∧
      ∀ i : Fin d, (z i : ℚ) = ∑ u ∈ P.pts, w u * ((u i - v i : ℤ) : ℚ) := by
  constructor
  · rintro ⟨w, hw0, hws, hwi⟩
    refine ⟨w, hw0, le_of_eq hws, fun i => ?_⟩
    have hi := hwi i
    simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply,
      Int.cast_add, Int.cast_mul, Int.cast_natCast] at hi
    simp only [Int.cast_sub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hws]; linarith
  · rintro ⟨w, hw0, hwl, hwi⟩
    refine ⟨fun u => w u + if u = v then (m : ℚ) - ∑ t ∈ P.pts, w t else 0,
      fun u hu => by dsimp only; split_ifs <;> linarith [hw0 u hu], ?_, fun i => ?_⟩
    · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hv, if_true, add_sub_cancel]
    · have hi := hwi i
      simp only [Int.cast_sub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hi
      simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply,
        Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul, Finset.sum_add_distrib, ite_mul,
        zero_mul, Finset.sum_ite_eq', hv, if_true]; linarith

/-- Monotonicity of toric very ampleness: if `m1 * P` is very ample and `m1 <= m2`, then `m2 * P`
is very ample. -/
theorem isVeryAmpleDilate_mono {d : ℕ} (P : LatticePolytope d) {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) (hva : P.IsVeryAmpleDilate m₁) :
    P.IsVeryAmpleDilate m₂ := fun v hv y hy =>
  AddSubmonoid.closure_mono (fun z hz => by
    obtain ⟨w, h0, hl, hi⟩ := (memDilate_shift_iff P hv.1 m₁ z).mp hz
    exact (memDilate_shift_iff P hv.1 m₂ z).mpr
      ⟨w, h0, hl.trans (Nat.cast_le.mpr hm), hi⟩) (hva v hv y hy)
private theorem cone_caratheodory {d : ℕ} (T : Finset (Fin d → ℤ)) (v y : Fin d → ℤ)
    (hy : ∃ w : (Fin d → ℤ) → ℚ, (∀ u ∈ T, 0 ≤ w u) ∧
      ∀ i : Fin d, (y i : ℚ) = ∑ u ∈ T, w u * ((u i - v i : ℤ) : ℚ)) :
    ∃ (S : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℚ), S ⊆ T ∧ (∀ u ∈ S, 0 < w u) ∧
      LinearIndependent ℚ (fun u : S => fun i : Fin d => ((u.1 i - v i : ℤ) : ℚ)) ∧
      ∀ i : Fin d, (y i : ℚ) = ∑ u ∈ S, w u * ((u i - v i : ℤ) : ℚ) := by
  have filt : ∀ (S : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℚ), (∀ u ∈ S, 0 ≤ w u) →
      ∀ i : Fin d, (∑ u ∈ S.filter (0 < w ·), w u * ((u i - v i : ℤ) : ℚ)) =
        ∑ u ∈ S, w u * ((u i - v i : ℤ) : ℚ) := fun S w hw i =>
    Finset.sum_subset (Finset.filter_subset _ S) fun u hu hn => by
      rw [le_antisymm (le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨hu, h⟩)) (hw u hu),
        zero_mul]
  suffices H : ∀ (n : ℕ) (S : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℚ),
      S.card = n → S ⊆ T → (∀ u ∈ S, 0 < w u) →
      (∀ i : Fin d, (y i : ℚ) = ∑ u ∈ S, w u * ((u i - v i : ℤ) : ℚ)) →
      ∃ (S' : Finset (Fin d → ℤ)) (w' : (Fin d → ℤ) → ℚ), S' ⊆ T ∧ (∀ u ∈ S', 0 < w' u) ∧
        LinearIndependent ℚ (fun u : S' => fun i : Fin d => ((u.1 i - v i : ℤ) : ℚ)) ∧
        ∀ i : Fin d, (y i : ℚ) = ∑ u ∈ S', w' u * ((u i - v i : ℤ) : ℚ) by
    obtain ⟨w₀, hw₀, hy₀⟩ := hy
    exact H _ (T.filter (0 < w₀ ·)) w₀ rfl (Finset.filter_subset _ T)
      (fun _ h => (Finset.mem_filter.mp h).2) fun i => (hy₀ i).trans (filt T w₀ hw₀ i).symm
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S w hc hST hwp hys
    by_cases hli : LinearIndependent ℚ (fun u : S => fun i : Fin d => ((u.1 i - v i : ℤ) : ℚ))
    · exact ⟨S, w, hST, hwp, hli, hys⟩
    · obtain ⟨g, hg0, u₀, hu₀⟩ := Fintype.not_linearIndependent_iff.mp hli
      let g' : S → ℚ := if 0 < g u₀ then g else -g
      have hu₀p : 0 < g' u₀ := by
        dsimp only [g']; split_ifs with h
        · exact h
        · simp only [Pi.neg_apply, neg_pos]; exact lt_of_le_of_ne (le_of_not_gt h) hu₀
      have hg'0 : ∀ i : Fin d, (∑ u : S, g' u * ((u.1 i - v i : ℤ) : ℚ)) = 0 := fun i => by
        have hi := congrFun hg0 i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        dsimp only [g']; split_ifs
        · exact hi
        · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hi, neg_zero]
      obtain ⟨um, hum, hmin⟩ := (Finset.univ.filter fun u : S => 0 < g' u).exists_min_image
        (fun u : S => w u.1 / g' u) ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀p⟩⟩
      have hgm : 0 < g' um := (Finset.mem_filter.mp hum).2
      let t : ℚ := w um.1 / g' um
      have htp : 0 < t := div_pos (hwp um.1 um.2) hgm
      let w₁ : (Fin d → ℤ) → ℚ := fun u => if h : u ∈ S then w u - t * g' ⟨u, h⟩ else 0
      have hw₁ : ∀ u ∈ S, 0 ≤ w₁ u := fun u hu => by
        simp only [w₁, dif_pos hu]
        by_cases h : 0 < g' ⟨u, hu⟩
        · linarith [(le_div_iff₀ h).mp
            (hmin ⟨u, hu⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))]
        · linarith [hwp u hu, mul_nonpos_of_nonneg_of_nonpos htp.le (le_of_not_gt h)]
      let S₁ := S.filter (0 < w₁ ·)
      have hlt : S₁.card < n := hc ▸ Finset.card_lt_card
        ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ S)).mpr
          ⟨um.1, um.2, by simp [w₁, um.2, t, div_mul_cancel₀ _ hgm.ne']⟩)
      refine ih S₁.card hlt S₁ w₁ rfl ((Finset.filter_subset _ S).trans hST)
        (fun _ h => (Finset.mem_filter.mp h).2) fun i => ?_
      rw [filt S w₁ hw₁ i, hys i, ← Finset.sum_attach S, ← Finset.sum_attach S (fun u => w₁ u * _)]
      have hsub : (∑ u ∈ S.attach, w₁ u.1 * ((u.1 i - v i : ℤ) : ℚ)) =
          (∑ u ∈ S.attach, w u.1 * ((u.1 i - v i : ℤ) : ℚ)) -
            t * ∑ u : S, g' u * ((u.1 i - v i : ℤ) : ℚ) := by
        change _ = _ - t * ∑ u ∈ S.attach, g' u * _; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun u _ => by simp only [w₁, dif_pos u.2]; ring
      rw [hsub, hg'0 i, mul_zero, sub_zero]
private theorem card_bad_mod_le (D a : ℕ) (hD : 2 ≤ D) (ha1 : 1 ≤ a) (haD : a < D) :
    ((Finset.Ico 1 (D - 1)).filter fun m => D - a < (m * a) % D).card ≤ a - 1 := by
  let g := Nat.gcd a D
  have hgp : 0 < g := Nat.gcd_pos_of_pos_left D (by omega)
  let a' := a / g; let D' := D / g
  have ha : a = a' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left a D)).symm
  have hDe : D = D' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right a D)).symm
  have hcop : Nat.Coprime a' D' := by
    simpa [a', D', g, Nat.div_self hgp] using
      Nat.gcd_div (Nat.gcd_dvd_left a D) (Nat.gcd_dvd_right a D)
  have hD'p : 0 < D' := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hDe; omega
  have ha'p : 1 ≤ a' := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at ha; omega
  let Bad := (Finset.range D).filter fun m => D - a < (m * a) % D
  refine (Finset.card_le_card fun m hm => ?_).trans ?_ (b := Bad.card)
  · simp only [Bad, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hm ⊢
    exact ⟨by omega, hm.2⟩
  refine (Finset.card_le_card_of_injOn (fun m => (((m % D') * a') % D', m / D'))
    (s := Bad) (t := Finset.Ico (D' - a' + 1) D' ×ˢ Finset.range g) (fun m hm => ?_)
    (fun m₁ _ m₂ _ he => ?_)).trans ?_
  · obtain ⟨hmD, hmod⟩ := Finset.mem_filter.mp hm
    rw [ha, hDe, ← Nat.mul_assoc, Nat.mul_mod_mul_right, ← Nat.sub_mul] at hmod
    have hrm : (m % D' * a') % D' = (m * a') % D' := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [← hrm] at hmod
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨(Nat.mul_lt_mul_right hgp).mp hmod, Nat.mod_lt _ hD'p⟩,
       Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (hDe ▸ Finset.mem_range.mp hmD))⟩
  · have h1 : m₁ % D' ≡ m₂ % D' [MOD D'] :=
      Nat.ModEq.cancel_right_of_coprime hcop.symm (congrArg Prod.fst he)
    rw [Nat.ModEq, Nat.mod_eq_of_lt (Nat.mod_lt _ hD'p), Nat.mod_eq_of_lt (Nat.mod_lt _ hD'p)] at h1
    have h2 : m₁ / D' = m₂ / D' := congrArg Prod.snd he
    rw [← Nat.div_add_mod m₁ D', ← Nat.div_add_mod m₂ D', h2, h1]
  · rw [Finset.card_product, Finset.card_range, Nat.card_Ico]
    have : a' < D' := by nlinarith
    have : (D' - (D' - a' + 1)) * g = a - g := by
      rw [show D' - (D' - a' + 1) = a' - 1 by omega, Nat.sub_mul, one_mul, ha]
    omega
private theorem finset_gcd_mul {ι : Type*} (s : Finset ι) (m : ℕ) (f : ι → ℕ) :
    (s.gcd fun i => m * f i) = m * s.gcd f := by
  let _ := Classical.typeDecidableEq ι
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih => rw [Finset.gcd_insert, Finset.gcd_insert, ih]; exact Nat.gcd_mul_left _ _ _
private theorem pigeonhole_mult {d : ℕ} (hd : 2 ≤ d) (D : ℕ) (a : Fin d → ℕ)
    (ha1 : ∀ i, 1 ≤ a i) (hsum : (∑ i, a i) < D) (hcop : Nat.Coprime D (Finset.univ.gcd a)) :
    ∃ k : ℕ, (∀ i, (k * a i) % D ≤ D - a i) ∧
      (∃ i, 0 < (k * a i) % D) ∧ (∃ i, (k * a i) % D < D - a i) := by
  have hsum_ge : d ≤ ∑ i, a i := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => ha1 i
  have halt : ∀ i, a i < D := fun i =>
    (Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)).trans_lt hsum
  let I := Finset.Ico 1 (D - 1)
  have hlt : (Finset.univ.biUnion fun i => I.filter fun k => D - a i < (k * a i) % D).card <
      I.card := by
    have h1 := Finset.card_biUnion_le (s := Finset.univ)
      (t := fun i => I.filter fun k => D - a i < (k * a i) % D)
    have h2 : (∑ i, (I.filter fun k => D - a i < (k * a i) % D).card) ≤ ∑ i, (a i - 1) :=
      Finset.sum_le_sum fun i _ => card_bad_mod_le D (a i) (by omega) (ha1 i) (halt i)
    have h3 : (∑ i, (a i - 1)) + d = ∑ i, a i :=
      ((congrArg (_ + ·) (by simp : d = ∑ _ : Fin d, 1)).trans
        Finset.sum_add_distrib.symm).trans
        (Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (ha1 i))
    have hI : I.card = D - 2 := by simp [I]; omega
    omega
  obtain ⟨k, hkI, hkB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hkI
  have hle : ∀ i, (k * a i) % D ≤ D - a i := fun i => Nat.le_of_not_lt fun h =>
    hkB (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hkI, h⟩⟩)
  have ndvd : ∀ t : ℕ, 1 ≤ t → t < D → ¬ ∀ i, D ∣ t * a i := fun t ht1 htD hall => by
    have hg : D ∣ t * Finset.univ.gcd a :=
      finset_gcd_mul Finset.univ t a ▸ Finset.dvd_gcd fun i _ => hall i
    exact absurd (Nat.le_of_dvd ht1 (hcop.dvd_of_dvd_mul_right hg)) (by omega)
  refine ⟨k, hle, ?_, ?_⟩
  · by_contra h
    exact ndvd k hk1 (by omega) fun i => Nat.dvd_of_mod_eq_zero
      (Nat.eq_zero_of_not_pos fun hp => h ⟨i, hp⟩)
  · by_contra h
    refine ndvd (k + 1) (by omega) (by omega) fun i => ?_
    have heq : (k * a i) % D = D - a i := le_antisymm (hle i) (Nat.le_of_not_lt fun hp => h ⟨i, hp⟩)
    refine ⟨k * a i / D + 1, ?_⟩
    have := Nat.div_add_mod (k * a i) D; have := halt i
    linarith [add_mul k 1 (a i), one_mul (a i), Nat.sub_add_cancel (halt i).le]

/-- Ewald-Wessels very-ampleness bound (1991), proved via finite modular pigeonhole: for every
dimension `d`, every lattice polytope `P` in `Z^d`, and every integer `m >= max 1 (d - 1)`, the
dilate `m * P` is very ample. -/
theorem isVeryAmpleDilate_of_ge {d : ℕ} (P : LatticePolytope d) {m : ℕ}
    (hm : max 1 (d - 1) ≤ m) :
    P.IsVeryAmpleDilate m := by
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  intro v hv y hy
  let M := AddSubmonoid.closure {z : Fin d → ℤ | P.memDilate m (z + m • v)}
  have hSgen : ∀ (z : Fin d → ℤ) (S : Finset (Fin d → ℤ)), S ⊆ P.pts →
      ∀ w : (Fin d → ℤ) → ℚ, (∀ u ∈ S, 0 ≤ w u) → (∑ u ∈ S, w u) ≤ (m : ℚ) →
      (∀ i, (z i : ℚ) = ∑ u ∈ S, w u * ((u i - v i : ℤ) : ℚ)) → z ∈ M :=
    fun z S hSP w hw hle hzi => AddSubmonoid.subset_closure
      ((memDilate_shift_iff P hv.1 m z).mpr ⟨fun u => if u ∈ S then w u else 0,
        fun u _ => by dsimp only; split_ifs with h; exacts [hw u h, le_rfl],
        by simpa [Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSP]
          using hle,
        fun i => by rw [hzi i, ← Finset.sum_subset hSP fun u _ h => by simp [h]]; exact
          Finset.sum_congr rfl fun u hu => by simp [hu]⟩)
  have hedge : ∀ u ∈ P.pts, u - v ∈ M := fun u hu =>
    hSgen (u - v) {u} (Finset.singleton_subset_iff.mpr hu) (fun _ => 1)
      (fun _ _ => zero_le_one) (by simpa using (Nat.cast_le.mpr hm1 : (1 : ℚ) ≤ m))
      (fun i => by simp)
  obtain ⟨S, w, hSP, hwp, hli, hys⟩ := cone_caratheodory P.pts v y hy
  have hcard : S.card ≤ d := by
    simpa [Module.finrank_fin_fun] using hli.fintype_card_le_finrank
  let zf : Fin d → ℤ := ∑ u ∈ S, ⌊w u⌋.toNat • (u - v)
  let y₀ : Fin d → ℤ := y - zf
  let f₀ : (Fin d → ℤ) → ℚ := fun u => w u - ⌊w u⌋.toNat
  have hf₀ : ∀ u ∈ S, 0 ≤ f₀ u ∧ f₀ u < 1 := fun u hu => by
    have hcast : (⌊w u⌋.toNat : ℚ) = ⌊w u⌋ := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (hwp u hu).le)
    exact ⟨by simp only [f₀, hcast]; linarith [Int.floor_le (w u)],
      by simp only [f₀, hcast]; linarith [Int.lt_floor_add_one (w u)]⟩
  have hy₀ : ∀ i, (y₀ i : ℚ) = ∑ u ∈ S, f₀ u * ((u i - v i : ℤ) : ℚ) := fun i => by
    simp only [y₀, zf, f₀, Pi.sub_apply, Finset.sum_apply, Int.cast_sub, Int.cast_sum, hys i,
      ← Finset.sum_sub_distrib, sub_mul]
    exact Finset.sum_congr rfl fun u _ => by
      change _ - (((⌊w u⌋.toNat : ℕ) * (u i - v i) : ℤ) : ℚ) = _; push_cast; rfl
  suffices hy₀M : y₀ ∈ M from sub_add_cancel y zf ▸
    M.add_mem hy₀M (M.sum_mem fun u hu => M.nsmul_mem (hedge u (hSP hu)) _)
  by_cases hsle : (∑ u ∈ S, f₀ u) ≤ (m : ℚ)
  · exact hSgen y₀ S hSP f₀ (fun u hu => (hf₀ u hu).1) hsle hy₀
  have hsgt : (m : ℚ) < ∑ u ∈ S, f₀ u := lt_of_not_ge hsle
  have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he => by
    simp [he] at hsgt; linarith [Nat.cast_nonneg (α := ℚ) m]
  have hslt : (∑ u ∈ S, f₀ u) < S.card := by
    simpa using Finset.sum_lt_sum (fun u hu => (hf₀ u hu).2.le)
      (let ⟨u, hu⟩ := hne; ⟨u, hu, (hf₀ u hu).2⟩)
  have hm_lt : m < S.card := by exact_mod_cast hsgt.trans hslt
  have hceq : S.card = d := by omega
  have hd2 : 2 ≤ d := by omega
  have hmeq : m = d - 1 := by omega
  let eS : Fin d ≃ S := (Fintype.equivFinOfCardEq (by simp [hceq])).symm
  let b : Fin d → Fin d → ℤ := fun j => (eS j).1 - v
  let Bz : Matrix (Fin d) (Fin d) ℤ := fun i j => b j i
  let Bq : Matrix (Fin d) (Fin d) ℚ := Bz.map Int.cast
  have hBli : LinearIndependent ℚ (fun j i => Bq i j) := hli.comp eS eS.injective
  have hdet : Bz.det ≠ 0 := fun h0 => by
    have hq0 : Bq.det = 0 := by simpa [Bq, h0] using (RingHom.map_det (Int.castRingHom ℚ) Bz).symm
    have hni : ¬ Function.Injective Bq.mulVecLin := fun hi => by
      have hsurj : ∀ y, ∃ x, Bq.mulVecLin x = y := LinearMap.injective_iff_surjective.mp hi
      choose col hcol using hsurj
      have hM : Bq * Matrix.of (fun i j => col (Pi.single j 1) i) = 1 := Matrix.ext fun i j => by
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
          eq_comm] using congrFun (hcol (Pi.single j 1)) i
      have := congrArg Matrix.det hM; simp [Matrix.det_mul, hq0] at this
    refine hni fun x₁ x₂ hx => funext fun j => sub_eq_zero.mp
      (Fintype.linearIndependent_iff.mp hBli (x₁ - x₂) (funext fun i => ?_) j)
    have hi := congrFun (show Bq.mulVecLin (x₁ - x₂) = 0 by rw [map_sub, hx, sub_self]) i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm] at hi ⊢; exact hi
  let Ds : ℕ := Bz.det.natAbs
  have hDsp : 0 < Ds := Int.natAbs_pos.mpr hdet
  have hDsq : (0 : ℚ) < Ds := Nat.cast_pos.mpr hDsp
  have hcram : ∀ (z : Fin d → ℤ) (lam : Fin d → ℚ), (∀ j, 0 ≤ lam j) →
      (∀ i, (z i : ℚ) = ∑ j, lam j * (b j i : ℚ)) →
      ∃ c : Fin d → ℕ, ∀ j, lam j = (c j : ℚ) / Ds := fun z lam hlam hzi => by
    have hmv : Bq.mulVec lam = fun i => (z i : ℚ) := funext fun i => by
      simp only [Matrix.mulVec, dotProduct, hzi i, mul_comm]; rfl
    have hadj : (Bz.adjugate.map (Int.cast : ℤ → ℚ)).mulVec (fun i => (z i : ℚ)) =
        (Bz.det : ℚ) • lam := by
      rw [show Bz.adjugate.map (Int.cast : ℤ → ℚ) = Bq.adjugate from
          RingHom.map_adjugate (Int.castRingHom ℚ) Bz,
        show (Bz.det : ℚ) = Bq.det from RingHom.map_det (Int.castRingHom ℚ) Bz,
        ← hmv, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    let num : Fin d → ℤ := fun j => Bz.det.sign * (Bz.adjugate.mulVec z) j
    refine ⟨fun j => (num j).toNat, fun j => ?_⟩
    have hj := congrFun hadj j
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hj
    have hms : (num j : ℚ) = Ds * lam j := by
      have hs : (Bz.det.sign : ℚ) * Bz.det = Ds := by
        have h1 : Bz.det.sign * Bz.det = (Ds : ℤ) := Int.sign_mul_self_eq_natAbs Bz.det
        exact_mod_cast h1
      have hmvz : ((Bz.adjugate.mulVec z) j : ℚ) = (Bz.det : ℚ) * lam j := by
        simpa [Matrix.mulVec, dotProduct] using hj
      dsimp only [num]; rw [Int.cast_mul, hmvz, ← mul_assoc, hs]
    have hnn : 0 ≤ num j := by
      exact_mod_cast (hms ▸ mul_nonneg hDsq.le (hlam j) : (0 : ℚ) ≤ num j)
    have htn : ((num j).toNat : ℚ) = num j := by exact_mod_cast Int.toNat_of_nonneg hnn
    rw [htn, hms, mul_div_cancel_left₀ _ hDsq.ne']
  have hind : ∀ (N : ℕ) (z : Fin d → ℤ) (c : Fin d → ℕ), (∑ j, c j) = N → (∀ j, c j < Ds) →
      (∀ i, (z i : ℚ) = ∑ j, ((c j : ℚ) / Ds) * (b j i : ℚ)) → z ∈ M := by
    intro N; induction N using Nat.strong_induction_on with
    | h N ih =>
      intro z c hcN hclt hzi
      by_cases hle : (∑ j, (c j : ℚ) / Ds) ≤ m
      · refine hSgen z S hSP (fun u => if h : u ∈ S then (c (eS.symm ⟨u, h⟩) : ℚ) / Ds else 0)
          (fun u hu => by simp only [dif_pos hu]; positivity) ?_ fun i => ?_
        · have he : (∑ u ∈ S, if h : u ∈ S then (c (eS.symm ⟨u, h⟩) : ℚ) / Ds else 0) =
              ∑ j, (c j : ℚ) / Ds := by
            rw [← Finset.sum_attach S]; exact Fintype.sum_equiv eS.symm _ _ fun u => dif_pos u.2
          exact he ▸ hle
        · rw [hzi i, ← Finset.sum_attach S]; symm
          exact Fintype.sum_equiv eS.symm _ _ fun u => by simp [u.2, b]
      have hgt : ((d - 1 : ℕ) : ℚ) < ∑ j, (c j : ℚ) / Ds := hmeq ▸ lt_of_not_ge hle
      have hcp : ∀ j, 1 ≤ c j := fun j => Nat.pos_of_ne_zero fun h0 => by
        have : (∑ l, (c l : ℚ) / Ds) ≤ ((d - 1 : ℕ) : ℚ) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), h0]; simp only [
            Nat.cast_zero, zero_div, zero_add]
          refine (Finset.sum_le_sum fun l _ => ((div_le_one hDsq).mpr
            (Nat.cast_le.mpr (hclt l).le))).trans ?_
          simp [Finset.card_erase_of_mem]
        linarith
      let a₀ : Fin d → ℕ := fun j => Ds - c j
      let g := Nat.gcd Ds (Finset.univ.gcd a₀)
      have hgp : 0 < g := Nat.gcd_pos_of_pos_left _ hDsp
      let D := Ds / g; let a : Fin d → ℕ := fun j => a₀ j / g
      have hDm : D * g = Ds := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      have ham : ∀ j, a j * g = a₀ j := fun j => Nat.div_mul_cancel
        ((Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (Finset.mem_univ j)))
      have ha1 : ∀ j, 1 ≤ a j ∧ a j < D := fun j => ⟨Nat.pos_of_ne_zero fun h => by
           have h1 := ham j; have := hclt j; rw [h, zero_mul] at h1; dsimp [a₀] at h1; omega,
         by have h1 := ham j; have := hcp j; have : a₀ j < Ds := by dsimp [a₀]; omega
            nlinarith⟩
      have hcop : Nat.Coprime D (Finset.univ.gcd a) := by
        have hbg : Finset.univ.gcd a * g = Finset.univ.gcd a₀ := by
          rw [mul_comm, ← finset_gcd_mul]
          exact Finset.gcd_congr rfl fun j _ => by rw [mul_comm, ham j]
        have : Nat.gcd D (Finset.univ.gcd a) * g = g := by rw [← Nat.gcd_mul_right, hDm, hbg]
        exact Nat.eq_of_mul_eq_mul_right hgp (this.trans (one_mul g).symm)
      have hDq : (0 : ℚ) < D := Nat.cast_pos.mpr (by have := (ha1 ⟨0, by omega⟩).2; omega)
      have hmu : ∀ j, 1 - (c j : ℚ) / Ds = (a j : ℚ) / D := fun j => by
        have h1 : 1 - (c j : ℚ) / Ds = (a₀ j : ℚ) / Ds := by
          rw [sub_div' hDsq.ne', one_mul, ← Nat.cast_sub (hclt j).le]
        have hg0 : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hgp.ne'
        rw [h1, ← hDm, ← ham j]; simp [mul_div_mul_right _ _ hg0]
      have hasum : (∑ j, a j) < D := by
        have h1 : (∑ j, (a j : ℚ)) / D < 1 := by
          rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_congr rfl fun j _ =>
              (div_eq_mul_inv (a j : ℚ) (D : ℚ)).symm.trans (hmu j).symm,
            Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
          have : ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
          linarith
        exact_mod_cast (div_lt_one hDq).mp h1
      obtain ⟨k, hkle, hkpos, hklt⟩ := pigeonhole_mult hd2 D a (fun j => (ha1 j).1) hasum hcop
      let zk : Fin d → ℤ := k • ((∑ j, b j) - z) - ∑ j, (k * a j / D) • b j
      let r : Fin d → ℚ := fun j => ((k * a j % D : ℕ) : ℚ) / D
      have hlam : ∀ j, (c j : ℚ) / Ds = ((D - a j : ℕ) : ℚ) / D := fun j => by
        rw [Nat.cast_sub (ha1 j).2.le, sub_div, div_self hDq.ne']; linarith [hmu j]
      have hrb : ∀ j, 0 ≤ r j ∧ r j ≤ (c j : ℚ) / Ds := fun j =>
        ⟨by positivity, hlam j ▸ div_le_div_of_nonneg_right (Nat.cast_le.mpr (hkle j)) hDq.le⟩
      have hzk : ∀ i, (zk i : ℚ) = ∑ j, r j * (b j i : ℚ) := fun i => by
        have h1 : (zk i : ℚ) = (k : ℚ) * ((∑ j, (b j i : ℚ)) - z i) -
            ∑ j, ((k * a j / D : ℕ) : ℚ) * (b j i : ℚ) := by
          simp only [zk, Pi.sub_apply, Finset.sum_apply, Int.cast_sub, Int.cast_sum]; congr 1
          · change (((k : ℕ) * (((∑ j, b j) i) - z i) : ℤ) : ℚ) = _
            simp only [Finset.sum_apply, Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_sum]
          · exact Finset.sum_congr rfl fun j _ => by
              change ((((k * a j / D : ℕ) : ℤ) * b j i : ℤ) : ℚ) = _; push_cast; rfl
        rw [h1, hzi i, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsub : (b j i : ℚ) - (c j : ℚ) / Ds * b j i = (a j : ℚ) / D * b j i := by
          rw [← hmu j]; ring
        have hdm : (D : ℚ) * ((k * a j / D : ℕ) : ℚ) + ((k * a j % D : ℕ) : ℚ) =
            (k : ℚ) * a j := by exact_mod_cast Nat.div_add_mod (k * a j) D
        rw [hsub, ← mul_assoc, ← sub_mul]; congr 1
        dsimp only [r]; have := hDq.ne'; field_simp; linarith
      have hzr : ∀ i, ((z - zk) i : ℚ) = ∑ j, ((c j : ℚ) / Ds - r j) * (b j i : ℚ) := fun i => by
        simp only [Pi.sub_apply, Int.cast_sub, hzi i, hzk i, ← Finset.sum_sub_distrib, sub_mul]
      obtain ⟨c₁, hc₁⟩ := hcram zk r (fun j => (hrb j).1) hzk
      obtain ⟨c₂, hc₂⟩ := hcram (z - zk) _ (fun j => sub_nonneg.mpr (hrb j).2) hzr
      have hcadd : ∀ j, c₁ j + c₂ j = c j := fun j => by
        have h : ((c₁ j : ℚ) + c₂ j) / Ds = (c j : ℚ) / Ds := by
          rw [add_div, ← hc₁ j, ← hc₂ j, add_sub_cancel]
        exact_mod_cast (div_left_inj' hDsq.ne').mp h
      have hc₁p : ∃ j, 0 < c₁ j := let ⟨j, hj⟩ := hkpos; ⟨j, by
        have : (0 : ℚ) < (c₁ j : ℚ) / Ds := hc₁ j ▸ div_pos (Nat.cast_pos.mpr hj) hDq
        exact_mod_cast (div_pos_iff_of_pos_right hDsq).mp this⟩
      have hc₂p : ∃ j, 0 < c₂ j := let ⟨j, hj⟩ := hklt; ⟨j, by
        have : (0 : ℚ) < (c₂ j : ℚ) / Ds := by
          rw [← hc₂ j, hlam j]; exact sub_pos.mpr (div_lt_div_of_pos_right (Nat.cast_lt.mpr hj) hDq)
        exact_mod_cast (div_pos_iff_of_pos_right hDsq).mp this⟩
      have hs12 : (∑ j, c₁ j) + ∑ j, c₂ j = N := by
        rw [← Finset.sum_add_distrib, ← hcN]; exact Finset.sum_congr rfl fun j _ => hcadd j
      have h1lt : ∑ j, c₁ j < N := by
        obtain ⟨j, hj⟩ := hc₂p
        have := Finset.single_le_sum (fun l _ => Nat.zero_le (c₂ l)) (Finset.mem_univ j); omega
      have h2lt : ∑ j, c₂ j < N := by
        obtain ⟨j, hj⟩ := hc₁p
        have := Finset.single_le_sum (fun l _ => Nat.zero_le (c₁ l)) (Finset.mem_univ j); omega
      rw [show z = zk + (z - zk) by simp]
      exact M.add_mem
        (ih _ h1lt zk c₁ rfl (fun j => by have := hcadd j; have := hclt j; omega)
          fun i => by simp_rw [← hc₁]; exact hzk i)
        (ih _ h2lt (z - zk) c₂ rfl (fun j => by have := hcadd j; have := hclt j; omega)
          fun i => by simp_rw [← hc₂]; exact hzr i)
  have hy₀f : ∀ i, (y₀ i : ℚ) = ∑ j, f₀ (eS j).1 * (b j i : ℚ) := fun i => by
    rw [hy₀ i, ← Finset.sum_attach S]; exact Fintype.sum_equiv eS.symm _ _ fun u => by simp [b]
  obtain ⟨c₀, hc₀⟩ := hcram y₀ (fun j => f₀ (eS j).1) (fun j => (hf₀ _ (eS j).2).1) hy₀f
  refine hind (∑ j, c₀ j) y₀ c₀ rfl (fun j => ?_) fun i => by simp_rw [← hc₀]; exact hy₀f i
  have : (c₀ j : ℚ) / Ds < 1 := hc₀ j ▸ (hf₀ _ (eS j).2).2
  exact_mod_cast (div_lt_one hDsq).mp this

/-- Every lattice polytope of ambient dimension `d <= 2` has very-ample semigroup equal to all of
`N` (`m * P` is very ample for every `m >= 1`). -/
theorem polytopeVeryAmpleSemigroup_eq_univ_of_le_two {d : ℕ} (hd : d ≤ 2)
    (P : LatticePolytope d) :
    polytopeVeryAmpleSemigroup P = Set.univ :=
  Set.eq_univ_of_forall fun m => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Or.inl rfl
    · exact Or.inr ⟨hm, isVeryAmpleDilate_of_ge P (by omega)⟩

/-- Every smooth (Delzant) lattice polytope in any ambient dimension `d` has very-ample semigroup
equal to all of `N`. -/
theorem polytopeVeryAmpleSemigroup_eq_univ_of_isSmooth {d : ℕ} (P : LatticePolytope d)
    (hsm : P.IsSmooth) :
    polytopeVeryAmpleSemigroup P = Set.univ := by
  have h1 : P.IsVeryAmpleDilate 1 := fun v hv y hy => by
    obtain ⟨B, hB, hsp⟩ := hsm v hv; obtain ⟨c, rfl⟩ := hsp y hy
    exact AddSubmonoid.sum_mem _ fun j _ => AddSubmonoid.nsmul_mem _
      (AddSubmonoid.subset_closure (by simpa using hB j)) _
  exact Set.eq_univ_of_forall fun m => (Nat.eq_zero_or_pos m).elim
    (fun h => Or.inl h) (fun hm => Or.inr ⟨hm, isVeryAmpleDilate_mono P hm h1⟩)

/-- Every lattice polytope `P` in `Z^d` has an ordinary numerical very-ample semigroup
`{0} union {m >= c}` with threshold `1 <= c <= max 1 (d - 1)`. -/
theorem exists_ordinary_threshold_polytope {d : ℕ} (P : LatticePolytope d) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ max 1 (d - 1) ∧ polytopeVeryAmpleSemigroup P = {0} ∪ {m : ℕ | c ≤ m} := by
  have hmin : ∀ M : ℕ, 1 ≤ M → P.IsVeryAmpleDilate M →
      ∃ c, 1 ≤ c ∧ c ≤ M ∧ P.IsVeryAmpleDilate c ∧ ∀ k, 1 ≤ k → k < c → ¬ P.IsVeryAmpleDilate k :=
    fun M => by
      induction M using Nat.strong_induction_on with
      | h M ih =>
        intro h1 hv
        by_cases hex : ∃ k, 1 ≤ k ∧ k < M ∧ P.IsVeryAmpleDilate k
        · obtain ⟨k, hk1, hkM, hkv⟩ := hex
          obtain ⟨c, hc1, hck, hcv, hcm⟩ := ih k hkM hk1 hkv
          exact ⟨c, hc1, hck.trans hkM.le, hcv, hcm⟩
        · exact ⟨M, h1, le_rfl, hv, fun k hk1 hkM hkv => hex ⟨k, hk1, hkM, hkv⟩⟩
  obtain ⟨c, hc1, hcle, hcv, hcm⟩ := hmin _ (le_max_left _ _) (isVeryAmpleDilate_of_ge P le_rfl)
  refine ⟨c, hc1, hcle, Set.ext fun m => ⟨?_, ?_⟩⟩
  · rintro (rfl | ⟨hm, hv⟩); exacts [Or.inl rfl, Or.inr (le_of_not_gt fun h => hcm m hm h hv)]
  · rintro (rfl | hm)
    exacts [Or.inl rfl, Or.inr ⟨lt_of_lt_of_le hc1 hm, isVeryAmpleDilate_mono P hm hcv⟩]
private def eZ (d : ℕ) (j : Fin d) : Fin d → ℤ := fun i => if i = j then 1 else 0

/-- Standard unimodular lattice `d`-simplex in `Z^d` with vertices `0, e_0, ..., e_{d-1}`. -/
def unitLatticeSimplex (d : ℕ) : LatticePolytope d where
  pts := insert 0 (Finset.univ.image fun j : Fin d => fun i : Fin d => if i = j then 1 else 0)
  nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
private theorem eZ_inj {d : ℕ} {j₁ j₂ : Fin d} (h : eZ d j₁ = eZ d j₂) : j₁ = j₂ := by
  have := congrFun h j₁; simp only [eZ, if_true] at this
  split_ifs at this with h'; exacts [h', by omega]
private theorem unitSimplex_spec (d : ℕ) :
    (unitLatticeSimplex d).IsFullDim ∧
      polytopeVeryAmpleSemigroup (unitLatticeSimplex d) = Set.univ := by
  let P := unitLatticeSimplex d
  have he : ∀ j, eZ d j ∈ P.pts := fun j =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  refine ⟨⟨0, Finset.mem_insert_self 0 _, eq_top_iff.mpr fun x _ => ?_⟩,
    polytopeVeryAmpleSemigroup_eq_univ_of_isSmooth P fun v hv => ?_⟩
  · rw [show x = ∑ j : Fin d, x j • fun i => (eZ d j i : ℚ) from funext fun i => by simp [eZ]]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨eZ d j, he j, by ext; simp⟩)
  · have hmem : ∀ u ∈ P.pts, P.memDilate 1 (u - v + v) := fun u hu =>
      ⟨fun t => if t = u then 1 else 0, fun _ _ => by dsimp only; split_ifs <;> norm_num,
        by simp [hu], fun i => by simp [ite_mul, hu]⟩
    have hpt : ∀ u ∈ P.pts, u = 0 ∨ ∃ l, u = eZ d l := fun u hu => by
      rcases Finset.mem_insert.mp hu with rfl | h
      · exact Or.inl rfl
      · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp h; exact Or.inr ⟨l, rfl⟩
    rcases hpt v hv.1 with rfl | ⟨k, rfl⟩
    · refine ⟨eZ d, fun j => by simpa using hmem (eZ d j) (he j), fun y ⟨w, hw, hy⟩ => ?_⟩
      have hnn : ∀ j, 0 ≤ y j := fun j => by
        have : (0 : ℚ) ≤ y j := hy j ▸ Finset.sum_nonneg fun u hu => mul_nonneg (hw u hu) (by
          rcases hpt u hu with rfl | ⟨l, rfl⟩
          · simp
          · simp only [eZ, Pi.zero_apply, sub_zero]; split_ifs <;> norm_num)
        exact_mod_cast this
      refine ⟨fun j => (y j).toNat, funext fun i => Eq.symm ?_⟩
      simp only [Finset.sum_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, eZ, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      exact Int.toNat_of_nonneg (hnn i)
    · refine ⟨fun j => (if j = k then 0 else eZ d j) - eZ d k,
        fun j => hmem _ (by split_ifs; exacts [Finset.mem_insert_self 0 _, he j]),
        fun y ⟨w, hw, hy⟩ => ?_⟩
      have hnn : ∀ j, j ≠ k → 0 ≤ y j := fun j hjk => by
        have : (0 : ℚ) ≤ y j := hy j ▸ Finset.sum_nonneg fun u hu => mul_nonneg (hw u hu) (by
          rcases hpt u hu with rfl | ⟨l, rfl⟩
          · simp [eZ, hjk]
          · simp only [eZ, hjk, if_false, sub_zero]; split_ifs <;> norm_num)
        exact_mod_cast this
      have hsn : ∑ i, y i ≤ 0 := by
        have : (∑ i, (y i : ℚ)) ≤ 0 := by
          simp_rw [hy]; rw [Finset.sum_comm]
          refine Finset.sum_nonpos fun u hu => ?_
          rw [← Finset.mul_sum]; refine mul_nonpos_of_nonneg_of_nonpos (hw u hu) ?_
          have h1 : (∑ i, (eZ d k i : ℚ)) = 1 := by simp [eZ]
          have hu1 : (∑ i, (u i : ℚ)) ≤ 1 := by
            rcases hpt u hu with rfl | ⟨l, rfl⟩; exacts [by simp, by simp [eZ]]
          simp only [Int.cast_sub, Finset.sum_sub_distrib]; linarith
        exact_mod_cast this
      let c : Fin d → ℕ := fun j => if j = k then (-∑ i, y i).toNat else (y j).toNat
      refine ⟨c, funext fun i => Eq.symm ?_⟩
      have hev : ((∑ j, c j • ((if j = k then 0 else eZ d j) - eZ d k)) i) =
          ∑ j, (c j : ℤ) * ((if j = k then (0 : Fin d → ℤ) else eZ d j) i - eZ d k i) := by
        simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun _ _ => rfl
      rw [hev, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      have hck : (c k : ℤ) = -∑ l, y l := by
        simp [c, Int.toNat_of_nonneg (neg_nonneg.mpr hsn)]
      by_cases hik : i = k
      · subst hik
        have hs : (∑ j ∈ Finset.univ.erase i,
            (c j : ℤ) * ((if j = i then (0 : Fin d → ℤ) else eZ d j) i - eZ d i i)) =
            -∑ j ∈ Finset.univ.erase i, y j := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j hj => ?_
          have hne := (Finset.mem_erase.mp hj).1
          simp [c, eZ, hne, hne.symm, Int.toNat_of_nonneg (hnn j hne)]
        rw [hs, if_pos rfl, hck]; simp only [Pi.zero_apply, eZ, if_true, zero_sub, mul_neg, mul_one]
        linarith [Finset.add_sum_erase Finset.univ y (Finset.mem_univ i)]
      · rw [if_pos rfl, show (0 : Fin d → ℤ) i - eZ d k i = 0 by simp [eZ, hik], mul_zero,
          zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩),
          Finset.sum_eq_zero fun j hj => by
            obtain ⟨hji, hjk⟩ := Finset.mem_erase.mp hj
            simp [eZ, (Finset.mem_erase.mp hjk).1, hik, Ne.symm hji], add_zero]
        simp [c, eZ, hik, Int.toNat_of_nonneg (hnn i hik)]

/-- Empty Reeve-type terminal lattice simplex in `Z^d` (`2 <= c <= d - 1`) with vertices `0`,
`e_0, ..., e_{d-2}`, and `e_0 + ... + e_{c-1} + c * e_{d-1}`, achieving exact very-ampleness
threshold `c`. -/
def terminalLatticeSimplex (d c : ℕ) : LatticePolytope d where
  pts := insert 0 (insert
    (fun i : Fin d => if i.1 + 1 = d then (c : ℤ) else if i.1 < c then 1 else 0)
    ((Finset.univ.filter (fun j : Fin d => j.1 + 1 < d)).image
      fun j : Fin d => fun i : Fin d => if i = j then 1 else 0))
  nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
private theorem isInt_zero {q : ℚ} (h0 : 0 ≤ q) (h1 : q < 1) : (∃ z : ℤ, q = z) → q = 0 := by
  rintro ⟨z, rfl⟩
  have : 0 ≤ z := by exact_mod_cast h0
  have : z < 1 := by exact_mod_cast h1
  exact_mod_cast (show z = 0 by omega)
private theorem isInt_add {q r : ℚ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hr0 : 0 < r) (hr1 : r < 1) :
    (∃ z : ℤ, r + q = z) → q = 1 - r := by
  rintro ⟨z, hz⟩
  have : (0 : ℤ) < z := by exact_mod_cast (by linarith : (0 : ℚ) < z)
  have : z < 2 := by exact_mod_cast (by linarith : (z : ℚ) < 2)
  have hz1 : (z : ℚ) = 1 := by exact_mod_cast (show z = 1 by omega)
  linarith
private theorem isInt_sub {q r : ℚ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∃ z : ℤ, q - r = z) → q = r := by
  rintro ⟨z, hz⟩
  have : (-1 : ℤ) < z := by exact_mod_cast (by linarith : (-1 : ℚ) < z)
  have : z < 1 := by exact_mod_cast (by linarith : (z : ℚ) < 1)
  have hz0 : (z : ℚ) = 0 := by exact_mod_cast (show z = 0 by omega)
  linarith
private theorem isInt_mul_nat {q : ℚ} {c : ℕ} (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∃ z : ℤ, q * c = z) → ∃ k : ℕ, k < c ∧ q = (k : ℚ) / c := by
  rintro ⟨z, hz⟩
  have hcq : (0 : ℚ) < c := Nat.cast_pos.mpr hc
  have hnn : 0 ≤ z := by exact_mod_cast (hz ▸ mul_nonneg hq0 hcq.le : (0 : ℚ) ≤ z)
  have hlt : z < c := by exact_mod_cast (by nlinarith : (z : ℚ) < c)
  refine ⟨z.toNat, by omega, (eq_div_iff hcq.ne').mpr ?_⟩
  rw [hz]; exact_mod_cast (Int.toNat_of_nonneg hnn).symm

/-- Exact very-ample semigroup of the terminal Reeve-type lattice simplex in `Z^d` for every
`d >= 3` and every `2 <= c <= d - 1`: `m * P` is very ample if and only if `m >= c`, so
`polytopeVeryAmpleSemigroup (terminalLatticeSimplex d c) = {0} union {m : N | c <= m}`. -/
theorem polytopeVeryAmpleSemigroup_terminalLatticeSimplex {d c : ℕ}
    (hc : 2 ≤ c) (hcd : c + 1 ≤ d) :
    (terminalLatticeSimplex d c).IsFullDim ∧
      polytopeVeryAmpleSemigroup (terminalLatticeSimplex d c) = {0} ∪ {m : ℕ | c ≤ m} := by
  let P := terminalLatticeSimplex d c
  let a : Fin d → ℤ := fun i => if i.1 + 1 = d then (c : ℤ) else if i.1 < c then 1 else 0
  let J : Finset (Fin d) := Finset.univ.filter fun j : Fin d => j.1 + 1 < d
  let Jc : Finset (Fin d) := Finset.univ.filter fun j : Fin d => j.1 < c
  let last : Fin d := ⟨d - 1, by omega⟩
  have hcp : 0 < c := by omega
  have hcq : (0 : ℚ) < c := Nat.cast_pos.mpr hcp
  have hal : a last = c := if_pos (by dsimp [last]; omega)
  have halt : ∀ i : Fin d, i.1 < c → a i = 1 := fun i h => by
    simp only [a, if_neg (show i.1 + 1 ≠ d by omega), if_pos h]
  have hamid : ∀ i : Fin d, c ≤ i.1 → i.1 + 1 < d → a i = 0 := fun i h1 h2 => by
    simp only [a, if_neg (show i.1 + 1 ≠ d by omega), if_neg (show ¬ i.1 < c by omega)]
  have hpts : ∀ u, u ∈ P.pts ↔ u = 0 ∨ u = a ∨ ∃ j ∈ J, u = eZ d j := fun u => by
    simp only [P, terminalLatticeSimplex, a, J, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro (h | h | ⟨j, hj, rfl⟩)
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ⟨j, hj, rfl⟩)]
    · rintro (h | h | ⟨j, hj, rfl⟩)
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ⟨j, hj, rfl⟩)]
  have h0P : (0 : Fin d → ℤ) ∈ P.pts := (hpts 0).mpr (Or.inl rfl)
  have haP : a ∈ P.pts := (hpts a).mpr (Or.inr (Or.inl rfl))
  have heP : ∀ j ∈ J, eZ d j ∈ P.pts := fun j hj => (hpts _).mpr (Or.inr (Or.inr ⟨j, hj, rfl⟩))
  have hJcJ : Jc ⊆ J := fun j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, by have := (Finset.mem_filter.mp hj).2; omega⟩
  have hJcc : Jc.card = c := (Finset.card_bij (s := Jc) (t := Finset.range c)
    (fun j _ => j.1) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ => Fin.ext) (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)).trans
    (Finset.card_range c)
  have ha0 : a ≠ 0 := fun h => by have := congrFun h last; rw [hal] at this; dsimp at this; omega
  have he0 : ∀ j, eZ d j ≠ 0 := fun j h => by simpa [eZ] using congrFun h j
  have hlj : ∀ j ∈ J, last ≠ j := fun j hj h => by
    have := (Finset.mem_filter.mp hj).2; have := congrArg Fin.val h; dsimp [last] at this; omega
  have hea : ∀ j ∈ J, eZ d j ≠ a := fun j hj h => by
    have := congrFun h last; simp only [eZ, hlj j hj, if_false, hal] at this; omega
  have hsumP : ∀ g : (Fin d → ℤ) → ℚ, (∑ u ∈ P.pts, g u) = g 0 + g a + ∑ j ∈ J, g (eZ d j) :=
    fun g => by
      change (∑ u ∈ insert 0 (insert a (J.image (eZ d))), g u) = _
      rw [Finset.sum_insert (by simp [ha0.symm, he0]),
        Finset.sum_insert (by simpa using fun j hj => hea j hj),
        Finset.sum_image fun _ _ _ _ h => eZ_inj h, add_assoc]
  have hJeval : ∀ (g : Fin d → ℚ) (i : Fin d),
      (∑ j ∈ J, g j * (eZ d j i : ℚ)) = if i ∈ J then g i else 0 := fun g i => by
    have : (∑ j ∈ J, g j * (eZ d j i : ℚ)) = ∑ j ∈ J, if i = j then g j else 0 :=
      Finset.sum_congr rfl fun j _ => by simp [eZ]
    rw [this, Finset.sum_ite_eq]
  have hil_iff : ∀ i : Fin d, i ∉ J ↔ i = last := fun i => ⟨fun h => Fin.ext (by
       simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at h; dsimp [last]; omega),
     fun h => h ▸ fun hJ => hlj last hJ rfl⟩
  have hfd : P.IsFullDim := by
    refine ⟨0, h0P, eq_top_iff.mpr fun x _ => ?_⟩
    let Sp := Submodule.span ℚ
      {y : Fin d → ℚ | ∃ u ∈ P.pts, y = fun i => ((u i - (0 : Fin d → ℤ) i : ℤ) : ℚ)}
    have heS : ∀ j ∈ J, (fun i => (eZ d j i : ℚ)) ∈ Sp := fun j hj =>
      Submodule.subset_span ⟨eZ d j, heP j hj, by ext; simp⟩
    have hlS : (fun i => (eZ d last i : ℚ)) ∈ Sp := by
      have heq : (fun i => (eZ d last i : ℚ)) = (c : ℚ)⁻¹ •
          ((fun i => (a i : ℚ)) - ∑ j ∈ Jc, fun i => (eZ d j i : ℚ)) := funext fun i => by
        simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, eZ, Int.cast_ite,
          Int.cast_one, Int.cast_zero, Finset.sum_ite_eq, Jc, Finset.mem_filter, Finset.mem_univ,
          true_and]
        by_cases hl : i = last
        · subst hl; rw [if_pos rfl, hal, if_neg (by dsimp [last]; omega)]; simp [hcq.ne']
        · have hiJ : i.1 + 1 < d := by have : i.1 ≠ d - 1 := fun h => hl (Fin.ext h); omega
          rw [if_neg hl]; by_cases h : i.1 < c
          · simp [halt i h, h]
          · simp [hamid i (by omega) hiJ, h]
      rw [heq]; exact Sp.smul_mem _ (Sp.sub_mem (Submodule.subset_span ⟨a, haP, by ext; simp⟩)
        (Sp.sum_mem fun j hj => heS j (hJcJ hj)))
    rw [show x = ∑ j : Fin d, x j • fun i => (eZ d j i : ℚ) from funext fun i => by simp [eZ]]
    exact Sp.sum_mem fun j _ => Sp.smul_mem _
      (if h : j ∈ J then heS j h else ((hil_iff j).mp h) ▸ hlS)
  have hnva : ∀ m, 1 ≤ m → m < c → ¬ P.IsVeryAmpleDilate m := fun m _ hmc hva => by
    have h0v : P.IsVertex 0 := ⟨h0P, fun _ => 1, fun u hu hne => by
      simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero, one_mul]
      rcases (hpts u).mp hu with rfl | rfl | ⟨j, _, rfl⟩
      · exact (hne rfl).elim
      · exact lt_of_lt_of_le (by simp [hal, hcq]) (Finset.single_le_sum
          (f := fun i => (a i : ℚ)) (fun i _ => by simp only [a]; split_ifs <;> positivity)
          (Finset.mem_univ last))
      · simp [eZ]⟩
    let w1 : Fin d → ℤ := fun i => if i = last then 1 else if i.1 < c then 1 else 0
    have hcone : P.memCone 0 w1 := by
      let wt : (Fin d → ℤ) → ℚ := fun u =>
        if u = a then 1 / c else if ∃ j ∈ Jc, u = eZ d j then ((c : ℚ) - 1) / c else 0
      refine ⟨wt, fun u _ => by
        dsimp only [wt]; split_ifs
        · positivity
        · exact div_nonneg (by linarith [show (2 : ℚ) ≤ c by exact_mod_cast hc]) hcq.le
        · exact le_rfl, fun i => ?_⟩
      rw [hsumP]; simp only [Pi.zero_apply, sub_zero, Int.cast_zero, mul_zero, zero_add]
      have hwa : wt a = 1 / c := if_pos rfl
      have hwe : ∀ j ∈ J, wt (eZ d j) = if j ∈ Jc then ((c : ℚ) - 1) / c else 0 := fun j hj => by
        simp only [wt, if_neg (hea j hj)]
        by_cases h1 : j ∈ Jc
        · rw [if_pos ⟨j, h1, rfl⟩, if_pos h1]
        · rw [if_neg fun ⟨j', hj', he⟩ => h1 (eZ_inj he ▸ hj'), if_neg h1]
      rw [hwa, Finset.sum_congr rfl fun j hj => by rw [hwe j hj], hJeval]
      by_cases hl : i = last
      · subst hl; simp [if_neg ((hil_iff last).mpr rfl), hal, w1, hcq.ne']
      · have hiJ : i ∈ J := Decidable.byContradiction fun h => hl ((hil_iff i).mp h)
        rw [if_pos hiJ]; by_cases h : i.1 < c
        · simp only [w1, hl, if_false, h, if_true, halt i h, Jc, Finset.mem_filter,
            Finset.mem_univ, true_and, Int.cast_one]; field_simp; ring
        · simp [w1, hl, h, Jc, hamid i (by omega) (Finset.mem_filter.mp hiJ).2]
    have hgen : ∀ z : Fin d → ℤ, P.memDilate m (z + m • (0 : Fin d → ℤ)) →
        z last = 0 ∨ 2 ≤ z last := fun z hz => by
      simp only [smul_zero, add_zero] at hz; obtain ⟨wt, hw0, hws, hwi⟩ := hz
      have hzl : (z last : ℚ) = wt a * c := by
        rw [hwi last, hsumP, hJeval, if_neg ((hil_iff last).mpr rfl), hal]; simp
      have hnn : 0 ≤ z last := by
        exact_mod_cast (hzl ▸ mul_nonneg (hw0 a haP) hcq.le : (0 : ℚ) ≤ z last)
      by_cases hz1 : z last = 1
      · exfalso
        have hwa : wt a = 1 / c := (eq_div_iff hcq.ne').mpr (by rw [← hzl, hz1, Int.cast_one])
        have hge1 : ∀ j ∈ Jc, (1 : ℚ) ≤ z j := fun j hj => by
          have hp : (0 : ℚ) < z j := by
            rw [hwi j, hsumP, hJeval, if_pos (hJcJ hj), hwa, halt j (Finset.mem_filter.mp hj).2]
            exact add_pos_of_pos_of_nonneg (by simp [hcq]) (hw0 _ (heP j (hJcJ hj)))
          have : (1 : ℤ) ≤ z j := Int.add_one_le_iff.mpr (by exact_mod_cast hp)
          exact_mod_cast this
        have h1 : (c : ℚ) ≤ ∑ j ∈ Jc, (z j : ℚ) := by
          simpa [hJcc] using Finset.sum_le_sum hge1
        have h2 : (∑ j ∈ Jc, (z j : ℚ)) = 1 + ∑ j ∈ Jc, wt (eZ d j) := by
          simp_rw [hwi, hsumP, hJeval]
          simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_add]
          rw [Finset.sum_add_distrib, Finset.sum_congr rfl fun j hj => by
              rw [halt j (Finset.mem_filter.mp hj).2, Int.cast_one, mul_one],
            Finset.sum_const, hJcc, nsmul_eq_mul, hwa, mul_one_div_cancel hcq.ne']
          exact congrArg (1 + ·) (Finset.sum_congr rfl fun j hj => if_pos (hJcJ hj))
        have h3 : (∑ j ∈ Jc, wt (eZ d j)) ≤ ∑ j ∈ J, wt (eZ d j) :=
          Finset.sum_le_sum_of_subset_of_nonneg hJcJ fun j hj _ => hw0 _ (heP j hj)
        have h4 := hws.symm.trans (hsumP wt)
        have h5 : (m : ℚ) + 1 ≤ c := by exact_mod_cast hmc
        have : 0 < wt a := by rw [hwa]; positivity
        linarith [hw0 0 h0P]
      · omega
    have : w1 last = 0 ∨ 2 ≤ w1 last := AddSubmonoid.closure_induction hgen (Or.inl rfl)
      (fun _ _ _ _ h1 h2 => by dsimp; omega) (hva 0 h0v w1 hcone)
    simp [w1] at this
  have hvac : P.IsVeryAmpleDilate c := fun v hv y ⟨w, hw0, hwi⟩ => by
    let M := AddSubmonoid.closure {z : Fin d → ℤ | P.memDilate c (z + c • v)}
    have hgen : ∀ (z : Fin d → ℤ) (g : (Fin d → ℤ) → ℚ), (∀ u ∈ P.pts, 0 ≤ g u) →
        (∑ u ∈ P.pts, g u) ≤ c →
        (∀ i, (z i : ℚ) = ∑ u ∈ P.pts, g u * ((u i - v i : ℤ) : ℚ)) → z ∈ M := fun z g h0 hl hi =>
      AddSubmonoid.subset_closure ((memDilate_shift_iff P hv.1 c z).mpr ⟨g, h0, hl, hi⟩)
    let zf : Fin d → ℤ := ∑ u ∈ P.pts, ⌊w u⌋.toNat • (u - v)
    have hzf : zf ∈ M := M.sum_mem fun u hu => M.nsmul_mem
      (hgen (u - v) (fun t => if t = u then 1 else 0) (fun _ _ => by split_ifs <;> norm_num)
        (by simp only [Finset.sum_ite_eq', hu, if_true]; exact_mod_cast hcp)
        fun i => by simp [ite_mul, hu]) _
    let y' : Fin d → ℤ := y - zf
    let f : (Fin d → ℤ) → ℚ := fun u => if u = v then 0 else w u - ⌊w u⌋.toNat
    have hfb : ∀ u ∈ P.pts, 0 ≤ f u ∧ f u < 1 := fun u hu => by
      dsimp only [f]; split_ifs
      · exact ⟨le_rfl, zero_lt_one⟩
      · have hc' : (⌊w u⌋.toNat : ℚ) = ⌊w u⌋ := by
          exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (hw0 u hu))
        rw [hc']; exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (w u)]⟩
    have hy' : ∀ i, (y' i : ℚ) = ∑ u ∈ P.pts, f u * ((u i - v i : ℤ) : ℚ) := fun i => by
      simp only [y', zf, Pi.sub_apply, Finset.sum_apply, nsmul_eq_mul, Pi.mul_apply,
        Pi.natCast_apply, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast, hwi i,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [f]; split_ifs with h
      · simp [h]
      · ring
    suffices y' ∈ M from sub_add_cancel y zf ▸ M.add_mem this hzf
    let S : ℚ := ∑ u ∈ P.pts, f u
    refine hgen y' f (fun u hu => (hfb u hu).1) (show S ≤ c from ?_) hy'
    have hS : S = f 0 + f a + ∑ j ∈ J, f (eZ d j) := hsumP f
    have hci : ∀ i : Fin d,
        ∃ z : ℤ, f a * a i + (if i ∈ J then f (eZ d i) else 0) - S * v i = z := fun i =>
      ⟨y' i, by
        have := hy' i
        simp only [Int.cast_sub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at this
        rw [this, hsumP (fun u => f u * u i), hJeval (fun j => f (eZ d j)) i]; simp [S]⟩
    have hsplit : (∑ j ∈ J, f (eZ d j)) = (∑ j ∈ Jc, f (eZ d j)) + ∑ j ∈ J \ Jc, f (eZ d j) := by
      rw [← Finset.sum_sdiff hJcJ, add_comm]
    have hJm : ∀ j ∈ J \ Jc, v j = 0 → f (eZ d j) = 0 := fun j hj hvj => by
      obtain ⟨hjJ, hjc⟩ := Finset.mem_sdiff.mp hj
      have hjc' : c ≤ j.1 := by
        simp only [Jc, Finset.mem_filter, Finset.mem_univ, true_and] at hjc; omega
      refine isInt_zero (hfb _ (heP j hjJ)).1 (hfb _ (heP j hjJ)).2 ?_
      simpa [hjJ, hvj, hamid j hjc' (Finset.mem_filter.mp hjJ).2] using hci j
    have hk_le : ∀ k : ℕ, 1 ≤ k → k < c →
        (k : ℚ) / c + c * (1 - (k : ℚ) / c) ≤ c := fun k hk1 hkc => by
      have : (k : ℚ) / c + c * (1 - (k : ℚ) / c) = c - k + (k : ℚ) / c := by field_simp; ring
      have : (k : ℚ) / c ≤ 1 := (div_le_one hcq).mpr (Nat.cast_le.mpr (by omega))
      have : (1 : ℚ) ≤ k := by exact_mod_cast hk1
      linarith
    have hfv : f v = 0 := if_pos rfl
    rcases (hpts v).mp hv.1 with rfl | rfl | ⟨j₀, hj₀, rfl⟩
    · obtain ⟨k, hkc, hfa⟩ := isInt_mul_nat hcp (hfb a haP).1 (hfb a haP).2
        (by simpa [hal, if_neg ((hil_iff last).mpr rfl)] using hci last)
      rw [hS, hfv, zero_add, hsplit, Finset.sum_eq_zero fun j hj => hJm j hj rfl, add_zero]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [Nat.cast_zero, zero_div] at hfa
        rw [hfa, zero_add, Finset.sum_eq_zero fun j hj => isInt_zero (hfb _ (heP j (hJcJ hj))).1
          (hfb _ (heP j (hJcJ hj))).2 (by simpa [hJcJ hj, hfa] using hci j)]; exact hcq.le
      · have hkp : 0 < (k : ℚ) / c := div_pos (Nat.cast_pos.mpr hk) hcq
        have hkl : (k : ℚ) / c < 1 := (div_lt_one hcq).mpr (Nat.cast_lt.mpr hkc)
        have hJce : ∀ j ∈ Jc, f (eZ d j) = 1 - (k : ℚ) / c := fun j hj =>
          isInt_add (hfb _ (heP j (hJcJ hj))).1 (hfb _ (heP j (hJcJ hj))).2 hkp hkl
            (by simpa [hJcJ hj, halt j (Finset.mem_filter.mp hj).2, hfa] using hci j)
        rw [hfa, Finset.sum_congr rfl hJce, Finset.sum_const, hJcc, nsmul_eq_mul]
        exact hk_le k hk hkc
    · let r : ℚ := S - ⌊S⌋
      have hr0 : 0 ≤ r := sub_nonneg.mpr (Int.floor_le S)
      have hr1 : r < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one S)
      have hJce : ∀ j ∈ Jc, f (eZ d j) = r := fun j hj => by
        obtain ⟨z, hz⟩ := hci j
        rw [hfv, zero_mul, zero_add, if_pos (hJcJ hj), halt j (Finset.mem_filter.mp hj).2,
          Int.cast_one, mul_one] at hz
        exact isInt_sub (hfb _ (heP j (hJcJ hj))).1 (hfb _ (heP j (hJcJ hj))).2 hr0 hr1
          ⟨z + ⌊S⌋, by change f (eZ d j) - (S - ⌊S⌋) = _; push_cast; linarith⟩
      obtain ⟨k, hkc, hrk⟩ := isInt_mul_nat hcp hr0 hr1 (by
        obtain ⟨z, hz⟩ := hci last
        rw [hfv, zero_mul, if_neg ((hil_iff last).mpr rfl), add_zero, zero_sub, hal,
          Int.cast_natCast] at hz
        exact ⟨-z - ⌊S⌋ * c, by change (S - ⌊S⌋) * c = _; push_cast; linarith⟩)
      have h1 : S = f 0 + k := by
        rw [hS, hfv, add_zero, hsplit, Finset.sum_eq_zero fun j hj => hJm j hj (by
          obtain ⟨hjJ, hjc⟩ := Finset.mem_sdiff.mp hj
          exact hamid j (by simp [Jc] at hjc; omega) (Finset.mem_filter.mp hjJ).2),
          add_zero, Finset.sum_congr rfl hJce, Finset.sum_const, hJcc, nsmul_eq_mul, hrk,
          mul_div_cancel₀ _ hcq.ne']
      have : (k : ℚ) + 1 ≤ c := by exact_mod_cast hkc
      linarith [(hfb 0 h0P).2]
    · obtain ⟨k, hkc, hfa⟩ := isInt_mul_nat hcp (hfb a haP).1 (hfb a haP).2
        (by simpa [hal, if_neg ((hil_iff last).mpr rfl), eZ, hlj j₀ hj₀] using hci last)
      have hJm0 : (∑ j ∈ J \ Jc, f (eZ d j)) = 0 := Finset.sum_eq_zero fun j hj => by
        by_cases h : j = j₀; · exact h ▸ hfv
        · exact hJm j hj (if_neg h)
      rw [hS, hsplit, hJm0, add_zero]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [Nat.cast_zero, zero_div] at hfa
        rw [hfa, add_zero, Finset.sum_eq_zero fun j hj => by
          by_cases h : j = j₀; · exact h ▸ hfv
          · exact isInt_zero (hfb _ (heP j (hJcJ hj))).1 (hfb _ (heP j (hJcJ hj))).2
              (by simpa [hJcJ hj, hfa, eZ, h] using hci j)]
        linarith [(hfb 0 h0P).2, show (2 : ℚ) ≤ c by exact_mod_cast hc]
      · have hkp : 0 < (k : ℚ) / c := div_pos (Nat.cast_pos.mpr hk) hcq
        have hkl : (k : ℚ) / c < 1 := (div_lt_one hcq).mpr (Nat.cast_lt.mpr hkc)
        have hJce : ∀ j ∈ Jc, j ≠ j₀ → f (eZ d j) = 1 - (k : ℚ) / c := fun j hj hne =>
          isInt_add (hfb _ (heP j (hJcJ hj))).1 (hfb _ (heP j (hJcJ hj))).2 hkp hkl
            (by simpa [hJcJ hj, halt j (Finset.mem_filter.mp hj).2, hfa, eZ, hne] using hci j)
        by_cases hj₀c : j₀ ∈ Jc
        · have hsumJc : (∑ j ∈ Jc, f (eZ d j)) = ((c - 1 : ℕ) : ℚ) * (1 - (k : ℚ) / c) := by
            rw [← Finset.add_sum_erase Jc _ hj₀c, hfv, zero_add,
              Finset.sum_congr rfl fun j hj => hJce j (Finset.mem_of_mem_erase hj)
                (Finset.mem_erase.mp hj).1,
              Finset.sum_const, Finset.card_erase_of_mem hj₀c, hJcc, nsmul_eq_mul]
          have hf0 : f 0 = 1 - (k : ℚ) / c := by
            obtain ⟨z, hz⟩ := hci j₀
            simp only [hj₀, if_true, hfv, add_zero, eZ, Int.cast_one, mul_one,
              halt j₀ (Finset.mem_filter.mp hj₀c).2, hfa] at hz
            have hSe : S = f 0 + (k : ℚ) / c + ((c - 1 : ℕ) : ℚ) * (1 - (k : ℚ) / c) := by
              rw [hS, hsplit, hJm0, add_zero, hfa, hsumJc]
            have hcm1 : ((c - 1 : ℕ) : ℚ) = (c : ℚ) - 1 := by
              rw [Nat.cast_sub hcp, Nat.cast_one]
            refine isInt_sub (hfb 0 h0P).1 (hfb 0 h0P).2 (by linarith) (by linarith)
              ⟨-z - ((c : ℤ) - k), ?_⟩
            have : ((c - 1 : ℕ) : ℚ) * (1 - (k : ℚ) / c) = (c : ℚ) - k - 1 + (k : ℚ) / c := by
              rw [hcm1]; field_simp; ring
            push_cast; linarith
          rw [hf0, hfa, hsumJc, Nat.cast_sub hcp, Nat.cast_one]; linarith [hk_le k hk hkc]
        · have hJc' : (∑ j ∈ Jc, f (eZ d j)) = c * (1 - (k : ℚ) / c) := by
            rw [Finset.sum_congr rfl fun j hj => hJce j hj fun h => hj₀c (h ▸ hj),
              Finset.sum_const, hJcc, nsmul_eq_mul]
          have hck : (k : ℚ) / c + c * (1 - (k : ℚ) / c) = (c : ℚ) - k + (k : ℚ) / c := by
            field_simp; ring
          have hf0 : f 0 = 1 - (k : ℚ) / c := by
            obtain ⟨z, hz⟩ := hci j₀
            have hjc' : c ≤ j₀.1 := by simp [Jc] at hj₀c; omega
            simp only [hj₀, if_true, hfv, eZ, hamid j₀ hjc' (Finset.mem_filter.mp hj₀).2,
              Int.cast_zero, mul_zero, add_zero, zero_sub, Int.cast_one, mul_one] at hz
            refine isInt_add (hfb 0 h0P).1 (hfb 0 h0P).2 hkp hkl ⟨-z - ((c : ℤ) - k), ?_⟩
            have : S = f 0 + (k : ℚ) / c + c * (1 - (k : ℚ) / c) := by
              rw [hS, hsplit, hJm0, add_zero, hfa, hJc']
            push_cast; linarith
          rw [hf0, hfa, hJc']; linarith [show (1 : ℚ) ≤ k by exact_mod_cast hk]
  refine ⟨hfd, Set.ext fun m => ⟨?_, ?_⟩⟩
  · rintro (rfl | ⟨hm, hv⟩)
    · exact Or.inl rfl
    · exact Or.inr (le_of_not_gt fun h => hnva m hm h hv)
  · rintro (rfl | hcm)
    · exact Or.inl rfl
    · exact Or.inr ⟨lt_of_lt_of_le hcp hcm, isVeryAmpleDilate_mono P hcm hvac⟩

/-- Complete classification of very-ample semigroups of full-dimensional lattice polytopes (normal
projective toric varieties) in a fixed ambient dimension `d`: a subset `S` of `N` arises if and
only if `S = {0} union {m : N | c <= m}` for some integer `1 <= c <= max 1 (d - 1)`. -/
theorem realizable_normalToricSemigroup_dim_iff (d : ℕ) (S : Set ℕ) :
    (∃ P : LatticePolytope d, P.IsFullDim ∧ polytopeVeryAmpleSemigroup P = S) ↔
      ∃ c : ℕ, 1 ≤ c ∧ c ≤ max 1 (d - 1) ∧ S = {0} ∪ {m : ℕ | c ≤ m} := by
  refine ⟨fun ⟨P, _, h⟩ => h ▸ exists_ordinary_threshold_polytope P, ?_⟩
  rintro ⟨c, hc1, hcle, rfl⟩
  by_cases h1 : c = 1
  · subst h1; refine ⟨unitLatticeSimplex d, (unitSimplex_spec d).1, ?_⟩
    rw [(unitSimplex_spec d).2]; ext m; simp; omega
  · have h := polytopeVeryAmpleSemigroup_terminalLatticeSimplex (d := d) (c := c)
      (by omega) (by omega)
    exact ⟨terminalLatticeSimplex d c, h.1, h.2⟩

/-- Complete classification of very-ample semigroups of full-dimensional lattice polytopes (normal
projective toric varieties) across all dimensions: a subset `S` of `N` arises if and only if `S`
is an ordinary numerical semigroup `{0} union {m : N | c <= m}` (`c >= 1`). -/
theorem realizable_normalToricSemigroup_iff (S : Set ℕ) :
    (∃ (d : ℕ) (P : LatticePolytope d), P.IsFullDim ∧ polytopeVeryAmpleSemigroup P = S) ↔
      ∃ c : ℕ, 1 ≤ c ∧ S = {0} ∪ {m : ℕ | c ≤ m} :=
  ⟨fun ⟨d, P, hf, hS⟩ =>
    let ⟨c, h1, _, he⟩ := (realizable_normalToricSemigroup_dim_iff d S).mp ⟨P, hf, hS⟩
    ⟨c, h1, he⟩,
   fun ⟨c, h1, he⟩ => ⟨c + 1, (realizable_normalToricSemigroup_dim_iff (c + 1) S).mpr
    ⟨c, h1, by omega, he⟩⟩⟩

open AlgebraicGeometry CategoryTheory in
/-- **Normal projective toric versus general projective dichotomy.**
For every field `k`:
1. the subsets `S subseteq N` realizable as the very ample semigroup of a full-dimensional lattice
   polytope (equivalently, a polarized normal projective toric variety) in some dimension `d >= 1`
   are precisely the ordinary numerical semigroups `{0} union {m | c <= m}` (`c >= 1`);
2. the subsets `S subseteq N` realizable as `veryAmpleSemigroup k p L` of an ample invertible
sheaf on an
   integral proper `k`-scheme are ALL numerical semigroups;
3. the containment (1) `subset` (2) is strict, witnessed by `<2, 5>` (realized on a projective
   non-normal monomial rational curve over `k`, and unrealizable by any full-dimensional lattice
   polytope in any dimension). -/
theorem normal_vs_nonnormal_toric_dichotomy (k : Type u) [Field k] :
    (∀ S : Set ℕ, (∃ (d : ℕ) (P : LatticePolytope d), 1 ≤ d ∧ P.IsFullDim ∧
        polytopeVeryAmpleSemigroup P = S) ↔
      IsOrdinaryNumericalSemigroup S) ∧
    (∀ S : Set ℕ, (∃ (X : Scheme.{u}) (_ : IsIntegral X) (p : X ⟶ Spec (.of k)) (_ : IsProper p)
        (L : X.Modules), IsAmpleOver k p L ∧ veryAmpleSemigroup k p L = S) ↔
      IsNumericalSemigroup S) ∧
    (IsNumericalSemigroup (AddSubmonoid.closure ({2, 5} : Set ℕ) : Set ℕ) ∧
      ¬ IsOrdinaryNumericalSemigroup (AddSubmonoid.closure ({2, 5} : Set ℕ) : Set ℕ)) := by
  refine ⟨fun S => ⟨fun ⟨d, P, _, hfd, hS⟩ =>
      (realizable_normalToricSemigroup_iff S).mp ⟨d, P, hfd, hS⟩, fun ⟨c, hc1, hS⟩ =>
      let ⟨P, hfd, hP⟩ := (realizable_normalToricSemigroup_dim_iff (c + 1) S).mpr
        ⟨c, hc1, by omega, hS⟩
      ⟨c + 1, P, by omega, hfd, hP⟩⟩, realizable_veryAmpleSemigroup_iff k, ?_, ?_⟩
  · refine ⟨nsClose_zero _, fun _ ha _ hb => nsClose_add ha hb,
      (Set.finite_lt_nat 4).subset fun n hn => ?_⟩
    have hn' : n ∉ nsClose ({2, 5} : Set ℕ) := hn
    rw [mem_nsClose_two_five_iff] at hn'; change n < 4; omega
  · rintro ⟨c, _, hc⟩
    have h2 : 2 ∈ ({0} : Set ℕ) ∪ {m : ℕ | c ≤ m} := hc ▸ AddSubmonoid.subset_closure (Or.inl rfl)
    have hc2 : c ≤ 2 := h2.resolve_left (by norm_num)
    have h3 : 3 ∈ nsClose ({2, 5} : Set ℕ) :=
      show 3 ∈ (AddSubmonoid.closure ({2, 5} : Set ℕ) : Set ℕ) from
        hc.symm ▸ Or.inr (show c ≤ 3 by omega)
    rw [mem_nsClose_two_five_iff] at h3; omega

end Mathoverflow512531

end
