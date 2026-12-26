import Juggler.Descent

namespace Juggler.Block028

private theorem checked1 : oddBlock 11 229377 = true := by decide +kernel
private theorem checked2 : oddBlock 11 231425 = true := by decide +kernel
private theorem checked3 : oddBlock 11 233473 = true := by decide +kernel
private theorem checked4 : oddBlock 11 235521 = true := by decide +kernel

theorem covered (i : Nat) (lo : 229377 ≤ i) (hi : i < 237569) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 233473
  ·
    by_cases cut1_2 : i < 231425
    ·
      exact oddBlockSound 11 229377 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 231425 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 235521
    ·
      exact oddBlockSound 11 233473 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 235521 checked4 i (by omega) (by omega)

end Juggler.Block028
