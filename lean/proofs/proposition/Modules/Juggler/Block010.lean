import Juggler.Descent

namespace Juggler.Block010

private theorem checked1 : oddBlock 11 81921 = true := by decide +kernel
private theorem checked2 : oddBlock 11 83969 = true := by decide +kernel
private theorem checked3 : oddBlock 11 86017 = true := by decide +kernel
private theorem checked4 : oddBlock 11 88065 = true := by decide +kernel

theorem covered (i : Nat) (lo : 81921 ≤ i) (hi : i < 90113) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 86017
  ·
    by_cases cut1_2 : i < 83969
    ·
      exact oddBlockSound 11 81921 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 83969 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 88065
    ·
      exact oddBlockSound 11 86017 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 88065 checked4 i (by omega) (by omega)

end Juggler.Block010
