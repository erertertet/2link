module

public import TwoLink.External.CrossTable

/-!
# Symmetric integral chain products

Add the signed transpose to the raw product. This preserves the
Leibniz identities and gives exact graded symmetry on chains. The
normalization in degree zero is consequently twice the point class.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Singular.Cross

open Op

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def s01 : Op 0 1 1 := (col 1).add (row 1).transpose
def s02 : Op 0 2 2 := (col 2).add (row 2).transpose
def s03 : Op 0 3 3 := (col 3).add (row 3).transpose
def s10 : Op 1 0 1 := (row 1).add (col 1).transpose
def s11 : Op 1 1 2 := p11.op.add p11.op.transpose.neg
def s12 : Op 1 2 3 := p12.op.add p21.op.transpose
def s13 : Op 1 3 4 := p13.op.add p31.op.transpose.neg
def s20 : Op 2 0 2 := (row 2).add (col 2).transpose
def s21 : Op 2 1 3 := p21.op.add p12.op.transpose
def s22 : Op 2 2 4 := p22.op.add p22.op.transpose
def s23 : Op 2 3 5 := p23.op.add p32.op.transpose
def s30 : Op 3 0 3 := (row 3).add (col 3).transpose
def s31 : Op 3 1 4 := p31.op.add p13.op.transpose.neg
def s32 : Op 3 2 5 := p32.op.add p23.op.transpose
def s33 : Op 3 3 6 := p33.op.add p33.op.transpose.neg

lemma d_s11 (a : Chain 1 X) (b : Chain 1 Y) :
    d 1 (s11.mul a b) = s01.mul (d 0 a) b - s10.mul a (d 0 b) := by
  simp only [s11,s01,s10,Op.add_mul,transpose_mul,Op.neg_mul,map_add,d_push,
    p11.rule,neg_one_smul,map_neg]
  abel

lemma d_s12 (a : Chain 1 X) (b : Chain 2 Y) :
    d 2 (s12.mul a b) = s02.mul (d 0 a) b - s11.mul a (d 1 b) := by
  simp only [s12,s02,s11,Op.add_mul,transpose_mul,Op.neg_mul,map_add,d_push,
    p12.rule,p21.rule,neg_one_smul,one_smul]
  abel

lemma d_s13 (a : Chain 1 X) (b : Chain 3 Y) :
    d 3 (s13.mul a b) = s03.mul (d 0 a) b - s12.mul a (d 2 b) := by
  simp only [s13,s03,s12,Op.add_mul,transpose_mul,Op.neg_mul,map_add,d_push,
    p13.rule,p31.rule,neg_one_smul,map_neg]
  abel

lemma d_s21 (a : Chain 2 X) (b : Chain 1 Y) :
    d 2 (s21.mul a b) = s11.mul (d 1 a) b + s20.mul a (d 0 b) := by
  simp only [s21,s11,s20,Op.add_mul,transpose_mul,Op.neg_mul,map_add,d_push,
    p21.rule,p12.rule,neg_one_smul,one_smul,map_neg]
  abel

lemma d_s22 (a : Chain 2 X) (b : Chain 2 Y) :
    d 3 (s22.mul a b) = s12.mul (d 1 a) b + s21.mul a (d 1 b) := by
  simp only [s22,s12,s21,Op.add_mul,transpose_mul,map_add,d_push,
    p22.rule,one_smul]
  abel

lemma d_s23 (a : Chain 2 X) (b : Chain 3 Y) :
    d 4 (s23.mul a b) = s13.mul (d 1 a) b + s22.mul a (d 2 b) := by
  simp only [s23,s13,s22,Op.add_mul,transpose_mul,Op.neg_mul,map_add,d_push,
    p23.rule,p32.rule,neg_one_smul,one_smul,map_neg]
  abel

lemma d_s31 (a : Chain 3 X) (b : Chain 1 Y) :
    d 3 (s31.mul a b) = s21.mul (d 2 a) b - s30.mul a (d 0 b) := by
  simp only [s31,s21,s30,Op.add_mul,transpose_mul,Op.neg_mul,map_add,d_push,
    p31.rule,p13.rule,neg_one_smul,map_neg]
  abel

lemma d_s32 (a : Chain 3 X) (b : Chain 2 Y) :
    d 4 (s32.mul a b) = s22.mul (d 2 a) b - s31.mul a (d 1 b) := by
  simp only [s32,s22,s31,Op.add_mul,transpose_mul,Op.neg_mul,map_add,d_push,
    p32.rule,p23.rule,neg_one_smul,one_smul]
  abel

lemma d_s33 (a : Chain 3 X) (b : Chain 3 Y) :
    d 5 (s33.mul a b) = s23.mul (d 2 a) b - s32.mul a (d 2 b) := by
  simp only [s33,s23,s32,Op.add_mul,transpose_mul,Op.neg_mul,map_add,d_push,
    p33.rule,neg_one_smul,map_neg]
  abel

lemma d_s20 (a : Chain 2 X) (b : Chain 0 Y) :
    d 1 (s20.mul a b) = s10.mul (d 1 a) b := by
  simp only [s20,s10,Op.add_mul,transpose_mul,map_add,d_push,d_row,d_col]

lemma s20_single (a : Chain 2 X) (τ : Simplex 0 Y) :
    s20.mul a (single τ) = (2 : ℤ) • push 2 (Product.horizontal (τ (center 0))) a := by
  rw [s20,Op.add_mul,transpose_mul,row_mul,col_mul,← push_comp,two_smul]
  rfl

lemma swap_s23 (a : Chain 2 X) (b : Chain 3 Y) :
    push 5 .prodSwap (s23.mul a b) = s32.mul b a := by
  have h : (ContinuousMap.prodSwap : C(X × Y, Y × X)).comp .prodSwap = .id (Y × X) :=
    ContinuousMap.ext fun _ => rfl
  rw [s23,s32,Op.add_mul,Op.add_mul,transpose_mul,transpose_mul,map_add,← push_comp,h,
    push_id,add_comm]

end TwoLink.Singular.Cross
