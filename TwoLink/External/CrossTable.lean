module

public import TwoLink.External.CrossFill

/-!
# Chain products through bidegree (3,3)

Construct the nine mixed bidegrees needed for two- and three-dimensional
cycles. In every square the lower Leibniz rules imply that the prescribed
boundary is closed.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Singular.Cross

open Op

def p11 : WithBoundary (col 1) (row 1) (-1) :=
  fill _ _ _ (by
    rw [prescribed,map_add,map_zsmul,d_col,d_row,base]
    simp)

def p12 : WithBoundary (col 2) p11.op (-1) :=
  fill _ _ _ (by
    rw [prescribed,map_add,map_zsmul,d_col,p11.rule]
    simp [d_d])

def p13 : WithBoundary (col 3) p12.op (-1) :=
  fill _ _ _ (by
    rw [prescribed,map_add,map_zsmul,d_col,p12.rule]
    simp [d_d])

def p21 : WithBoundary p11.op (row 2) 1 :=
  fill _ _ _ (by
    rw [prescribed,map_add,map_zsmul,p11.rule,d_row]
    simp [d_d])

def p22 : WithBoundary p12.op p21.op 1 :=
  fill _ _ _ (by
    rw [prescribed,map_add,map_zsmul,p12.rule,p21.rule]
    simp [d_d])

def p23 : WithBoundary p13.op p22.op 1 :=
  fill _ _ _ (by
    rw [prescribed,map_add,map_zsmul,p13.rule,p22.rule]
    simp [d_d])

def p31 : WithBoundary p21.op (row 3) (-1) :=
  fill _ _ _ (by
    rw [prescribed,map_add,map_zsmul,p21.rule,d_row]
    simp [d_d])

def p32 : WithBoundary p22.op p31.op (-1) :=
  fill _ _ _ (by
    rw [prescribed,map_add,map_zsmul,p22.rule,p31.rule]
    simp [d_d])

def p33 : WithBoundary p23.op p32.op (-1) :=
  fill _ _ _ (by
    rw [prescribed,map_add,map_zsmul,p23.rule,p32.rule]
    simp [d_d])

end TwoLink.Singular.Cross
