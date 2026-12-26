import Juggler.Descent

namespace Juggler.Block432

private theorem checked1 : oddBlock 11 3538945 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3540993 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3543041 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3545089 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3538945 ≤ i) (hi : i < 3547137) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3543041
  ·
    by_cases cut1_2 : i < 3540993
    ·
      exact oddBlockSound 11 3538945 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3540993 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3545089
    ·
      exact oddBlockSound 11 3543041 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3545089 checked4 i (by omega) (by omega)

end Juggler.Block432
