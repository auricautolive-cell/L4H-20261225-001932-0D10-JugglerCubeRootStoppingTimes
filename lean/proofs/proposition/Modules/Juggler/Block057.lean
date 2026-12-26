import Juggler.Descent

namespace Juggler.Block057

private theorem checked1 : oddBlock 11 466945 = true := by decide +kernel
private theorem checked2 : oddBlock 11 468993 = true := by decide +kernel
private theorem checked3 : oddBlock 11 471041 = true := by decide +kernel
private theorem checked4 : oddBlock 11 473089 = true := by decide +kernel

theorem covered (i : Nat) (lo : 466945 ≤ i) (hi : i < 475137) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 471041
  ·
    by_cases cut1_2 : i < 468993
    ·
      exact oddBlockSound 11 466945 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 468993 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 473089
    ·
      exact oddBlockSound 11 471041 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 473089 checked4 i (by omega) (by omega)

end Juggler.Block057
