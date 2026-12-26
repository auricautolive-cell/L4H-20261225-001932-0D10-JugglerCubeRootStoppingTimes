import Juggler.Descent

namespace Juggler.Block445

private theorem checked1 : oddBlock 11 3645441 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3647489 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3649537 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3651585 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3645441 ≤ i) (hi : i < 3653633) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3649537
  ·
    by_cases cut1_2 : i < 3647489
    ·
      exact oddBlockSound 11 3645441 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3647489 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3651585
    ·
      exact oddBlockSound 11 3649537 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3651585 checked4 i (by omega) (by omega)

end Juggler.Block445
