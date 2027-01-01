"""Allow two Lean processes per lock directory. Preserve the file locks across exec."""
import fcntl, os, sys, time
from pathlib import Path
folder=Path(os.getenv('PROOF_LOCK_DIR',str(Path(__file__).resolve().parent/'.locks')))
folder.mkdir(parents=True,exist_ok=True)
slots = [open(folder/str(i), 'a+b') for i in range(2)]
while True:
    for slot in slots:
        try:
            fcntl.flock(slot, fcntl.LOCK_NB|fcntl.LOCK_EX)
        except BlockingIOError:
            continue
        os.set_inheritable(slot.fileno(), True)
        os.execvp(sys.argv[1],sys.argv[1:])
    time.sleep(.12)
