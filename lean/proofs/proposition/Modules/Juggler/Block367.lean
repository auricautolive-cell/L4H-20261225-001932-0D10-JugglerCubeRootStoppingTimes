import Juggler.Descent

namespace Juggler.Block367

private theorem checked1 : oddBlock 11 3006465 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3008513 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3010561 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3012609 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3006465 ≤ i) (hi : i < 3014657) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3010561
  ·
    by_cases cut1_2 : i < 3008513
    ·
      exact oddBlockSound 11 3006465 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3008513 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3012609
    ·
      exact oddBlockSound 11 3010561 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3012609 checked4 i (by omega) (by omega)

end Juggler.Block367
