import Juggler.Descent

namespace Juggler.Block284

private theorem checked1 : oddBlock 11 2326529 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2328577 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2330625 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2332673 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2326529 ≤ i) (hi : i < 2334721) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2330625
  ·
    by_cases cut1_2 : i < 2328577
    ·
      exact oddBlockSound 11 2326529 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2328577 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2332673
    ·
      exact oddBlockSound 11 2330625 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2332673 checked4 i (by omega) (by omega)

end Juggler.Block284
