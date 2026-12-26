import Juggler.Descent

namespace Juggler.Block387

private theorem checked1 : oddBlock 11 3170305 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3172353 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3174401 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3176449 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3170305 ≤ i) (hi : i < 3178497) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3174401
  ·
    by_cases cut1_2 : i < 3172353
    ·
      exact oddBlockSound 11 3170305 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3172353 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3176449
    ·
      exact oddBlockSound 11 3174401 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3176449 checked4 i (by omega) (by omega)

end Juggler.Block387
