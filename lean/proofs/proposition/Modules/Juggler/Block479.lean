import Juggler.Descent

namespace Juggler.Block479

private theorem checked1 : oddBlock 11 3923969 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3926017 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3928065 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3930113 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3923969 ≤ i) (hi : i < 3932161) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3928065
  ·
    by_cases cut1_2 : i < 3926017
    ·
      exact oddBlockSound 11 3923969 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3926017 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3930113
    ·
      exact oddBlockSound 11 3928065 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3930113 checked4 i (by omega) (by omega)

end Juggler.Block479
