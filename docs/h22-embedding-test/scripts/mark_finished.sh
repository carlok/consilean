#!/bin/bash
# For LabZero: creates FINISHED when run.py has ended well, so after the last step on the card. Does not use the card.
cd /home/consilean/job; for i in $(seq 2880); do grep -q '"state": "finished"' state-all.json && { touch FINISHED; exit 0; }; sleep 10; done
