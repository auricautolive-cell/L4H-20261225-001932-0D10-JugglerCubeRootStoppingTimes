import Juggler.Descent

namespace Juggler.Block415

private theorem checked1 : oddBlock 11 3399681 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3401729 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3403777 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3405825 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3399681 ≤ i) (hi : i < 3407873) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3403777
  ·
    by_cases cut1_2 : i < 3401729
    ·
      exact oddBlockSound 11 3399681 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3401729 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3405825
    ·
      exact oddBlockSound 11 3403777 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3405825 checked4 i (by omega) (by omega)

end Juggler.Block415
