import Juggler.Descent

namespace Juggler.Block463

private theorem checked1 : oddBlock 11 3792897 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3794945 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3796993 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3799041 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3792897 ≤ i) (hi : i < 3801089) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3796993
  ·
    by_cases cut1_2 : i < 3794945
    ·
      exact oddBlockSound 11 3792897 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3794945 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3799041
    ·
      exact oddBlockSound 11 3796993 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3799041 checked4 i (by omega) (by omega)

end Juggler.Block463
