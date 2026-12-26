import Juggler.Descent

namespace Juggler.Block307

private theorem checked1 : oddBlock 11 2514945 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2516993 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2519041 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2521089 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2514945 ≤ i) (hi : i < 2523137) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2519041
  ·
    by_cases cut1_2 : i < 2516993
    ·
      exact oddBlockSound 11 2514945 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2516993 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2521089
    ·
      exact oddBlockSound 11 2519041 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2521089 checked4 i (by omega) (by omega)

end Juggler.Block307
