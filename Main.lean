import LeanPrism.LspServer
import LeanPrism.Environment

def main (args : List String) : IO UInt32 := do
  IO.eprintln s!"[LeanPrism] Starting with args: {args}"
  LeanPrism.Environment.initEnvironment
  match args with
  | "--worker" :: _ =>
    IO.eprintln "[LeanPrism] Starting as worker"
    Lean.Server.FileWorker.workerMain {}
  | _ =>
    IO.eprintln "[LeanPrism] Starting as watchdog"
    Lean.Server.Watchdog.watchdogMain args
