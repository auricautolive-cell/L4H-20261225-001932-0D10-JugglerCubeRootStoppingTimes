import Juggler.Descent

namespace Juggler.Block368

private theorem checked1 : oddBlock 11 3014657 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3016705 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3018753 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3020801 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3014657 ≤ i) (hi : i < 3022849) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3018753
  ·
    by_cases cut1_2 : i < 3016705
    ·
      exact oddBlockSound 11 3014657 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3016705 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3020801
    ·
      exact oddBlockSound 11 3018753 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3020801 checked4 i (by omega) (by omega)

end Juggler.Block368
