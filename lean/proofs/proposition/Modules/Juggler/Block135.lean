import Juggler.Descent

namespace Juggler.Block135

private theorem checked1 : oddBlock 11 1105921 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1107969 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1110017 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1112065 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1105921 ≤ i) (hi : i < 1114113) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1110017
  ·
    by_cases cut1_2 : i < 1107969
    ·
      exact oddBlockSound 11 1105921 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1107969 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1112065
    ·
      exact oddBlockSound 11 1110017 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1112065 checked4 i (by omega) (by omega)

end Juggler.Block135
